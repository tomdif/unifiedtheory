# A fourth-power bound and a reduction to readings odd under all four reflections

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Momentum input](WILSON_MOMENTUM_UPPER.md) · [General band bound](WILSON_BAND_UPPER.md) · [Finite checks](scripts/wilson_odd_upper.py) · [Record](data/wilson_odd_upper.json) · [Lean](UnifiedTheory/Audit/WilsonOddUpper.lean)

A reflection sign gives more than the quadratic bound. The argument compares the **ordinary variance** of a weighted sum of translates with the **reflected** spectrum in each of the four coordinate directions. No continuous rotation symmetry or Lorentz covariance is needed.

The [timing bound](WILSON_ODD_SHARPNESS.md) controls displacement information for the bit in §8 and tests how far the inverse fourth moment can be improved under reflection and transfer alone.

## 1. Result

Use the ordered limits and the pressure and transfer assumptions of [the momentum estimate, §§1–4](WILSON_MOMENTUM_UPPER.md). Center a real uniformly bounded mark $F$ in a four-dimensional cube of physical side $a>0$. Assume it has definite parities $\sigma_i=\pm1$ under the four reflections through the center, including the action on orientations of links. Every real reading splits into sixteen pieces of this kind. Put $U=\lim\mathbb E F^2$ along the extraction. When direction $i$ is read as time, translate the mark so it occupies $[0,a]$ in that direction. Denote its finite-energy limiting reflected measure by $\nu_i$. Choose a common extraction for the four pairings. All statements hold for every such extraction.

If **at least one** $\sigma_i=-1$, there is an absolute constant $C$ such that for **every** choice of time direction,
$$
 \boxed{\displaystyle
       \nu_i\{0\le E\le v\}\le C U(av)^4.}                        \tag{1}
$$
In particular there is no static atom. The statement includes energy zero in the limiting measure. For a linear combination of the fifteen nontrivial parity pieces the same conclusion holds with an additional factor at most fifteen by Cauchy–Schwarz and ordinary orthogonality.

If **all four** $\sigma_i=-1$, then
$$
 \boxed{\displaystyle
   \sum_{i=0}^3\int_{E>0}(2aE)^{-4}\,d\nu_i\le260\,U .}            \tag{2}
$$
Thus each fixed such measure has $\nu_i(0<E\le v)=o((av)^4)$ as $v\downarrow0$. The little-oh conclusion need not be uniform over marks. For example, summing the four band masses at $av=0.01$ costs at most $0.00416\%$ of $U$ by (2). Section 5 shows that complete exclusion for the class in (2) on a **common** energy interval would suffice for all bounded local readings.

## 2. An ordinary variance with four transfer expansions

Put $b=2a$ and take a grid of spatial and temporal translations by $b$, rounded with the side at the cutoff. On $\mathbb Z^4$ let
$$
 R(z)=\lim \mathbb E[F\,\tau_{bz}F].
$$
Extract these countably many limits together. Then $R(0)=U$, $|R(z)|\le U$ and $R$ is positive definite by ordinary translation invariance. For $|z_i|\ge1$ the two supports in direction $i$ are strictly separated. Write $y=bE$ and $\theta=b\mathbf p$ in that reading. The transfer expansion gives
$$
 R(z)=\sigma_i\int e^{-(|z_i|-1/2)y}
                    e^{i\theta\cdot z_{\perp i}}\,d\nu_i,\qquad
                 |\theta_j|\le y.                               \tag{3}
$$
The sign and the half step come from reflecting the first mark about its facing boundary. Reflection in the original center makes $R$ even in each coordinate. The positive free gap removes any contact term. The comparison at half period discards strictly negative energy tails and the momentum estimate gives tightness at bounded energies and the indicated cone. Each $\nu_i$ has mass at most $U$ by ordinary Cauchy–Schwarz. In particular (3) retains any possible limiting atom at zero.

For $t>0$ put
$$
 B(t)=\sum_{z\in\mathbb Z^4} e^{-t|z|_1} R(z),\qquad
 P_t(\xi)=\sum_{j\in\mathbb Z}e^{-t|j|}e^{ij\xi}
            =\frac{\sinh t}{\cosh t-\cos\xi}>0 .
$$
We have $B(t)\ge0$. Indeed the weight is the autocorrelation of the product of four one-sided sequences $\sqrt{1-e^{-2t}}\,e^{-tj}1_{j\ge0}$. Use finite truncations in the ordinary variance and absolute convergence. The same argument on a three-dimensional slice shows $H_i(t)=\sum_{z_i=0} e^{-t|z|_1} R(z)\ge0$. By (3),
$$
 \begin{aligned}
 B(t)&=H_i(t)+\sigma_i I_i(t),\\
 I_i(t)&=\int\frac{2e^{y/2}}{e^{t+y}-1}
                         \prod_{j\ne i}P_t(\theta_j)\,d\nu_i\ge0 .
 \end{aligned}                                                     \tag{4}
$$
Here the notation $j\ne i$ uses the three remaining axes. Formula (4) is exact for every $t>0$.

## 3. From one negative sign to four powers

For $n\ge1$ put $f(n)=\max_i\int e^{-(n-1/2)y}d\nu_i$. At $\|z\|_\infty=n$ choose a largest coordinate in (3) to obtain $|R(z)|\le f(n)$. Each three-dimensional slice therefore has
$$
       H_i(t)\le H(t):=U+\sum_{n\ge1}(24n^2+2)e^{-tn} f(n).
$$
The coefficient is the number of lattice points in a cubical shell. Taking an odd direction in (4) gives $0\le B(t)\le H(t)$. Reading (4) in any direction now gives $I_i(t)\le2H(t)$.

For $0\le y\le t\le1$ and $|\theta_j|\le y$,
$$
 P_t(\theta_j)\ge\frac1{2t},\qquad
       \frac{2e^{y/2}}{e^{t+y}-1}\ge\frac1{4t}.
$$
Indeed $\sinh t\ge t$, $\cosh t-1\le t^2$, $1-\cos\theta_j\le t^2/2$ and $e^{2t}-1\le(e^2-1)t<8t$ by convexity. Consequently
$$
 N_i(t):=\nu_i\{0\le y\le t\}\le 64\,t^4 H(t).                     \tag{5}
$$
This inequality improves itself. If $N_i(t)\le C_\alpha U t^\alpha$ for all axes and $0<t\le1$, with $\alpha\ge0$, then $f(n)\le C'_\alpha U n^{-\alpha}$. Integrate $(n-1/2)e^{-(n-1/2)t}N_i(t)$ over $t>0$, using the total mass bound above one. This formula includes a possible atom at zero. For $\alpha<3$ summing the shells gives $H(t)\le C''_\alpha U t^{\alpha-3}$ by the exponential integral comparison. At $\alpha=3$ the loss is at most $1+\log(1/t)$ times a constant. For $\alpha>3$ the bound on $H$ is uniform down to zero.

Start with $\alpha=0$ from the total mass. Substitution in (5) successively gives exponents $1,2,3$, then $4$ with one logarithm. This implies exponent $7/2$, so the final substitution gives exponent $4$ without a logarithm. Rescale $y=2aE$ to obtain (1). In particular the ordinary covariance restricted to any coordinate hyperplane on this grid is absolutely summable. Its global bound is $|R(z)|\le C'U(1+\|z\|_\infty)^{-4}$.

## 4. When all signs are negative

Differentiate the absolutely convergent series for $B(t)$ at $t>0$. Each derivative term has a factor $|z_i|$, eliminating precisely the short slice that was estimated in §3. With four negative signs (3) gives
$$
 B'(t)=\sum_i J_i(t),\qquad
 J_i(t)=\int
 \frac{2 e^{y/2}e^{t+y}}{(e^{t+y}-1)^2}
              \prod_{j\ne i}P_t(\theta_j)\,d\nu_i\ge0.              \tag{6}
$$
Indeed the coefficient is the first moment of a geometric series. As $t\to\infty$, $B(t)\to U$. Since $B(t)\ge0$, the integral of the right hand side over the full half-line is at most $U$.

For $0\le y\le t\le1$, the temporal factor in (6) is $e^{y/2}/[2\sinh^2((t+y)/2)]\ge1/(8t^2)$ using $\sinh t\le2t$. Together with the spatial factors this gives
$$
        \sum_i\int_0^1 t^{-5} N_i(t)\,dt \le 64 U .
$$
Tonelli gives $\sum_i\int_{0<y\le1}(y^{-4}-1)d\nu_i\le256U$. Adding at most the four total masses proves (2). Integrability at zero gives the little-oh conclusion by restricting the inverse moment to a shrinking band. No spatial summability at $t=0$ was used in (6).

## 5. Every surviving band has a witness in the class of (2)

Fix one time direction, labelled zero. Enclose an arbitrary bounded local reading in a cube, translating forward in time if necessary. Finite time translation multiplies finite-energy weights by a strictly positive exponential. Decompose into reflection parities. If the original reading has nonzero limiting mass on a Borel energy band $I\subset(0,\infty)$, at least one definite-parity piece $A$ has positive mass there. This follows from the quadratic form bound by sixteen times the sum of the pieces, including on a common extraction of the pairings.

Take any fixed distance $d>0$ with matching rounded steps on the grid. Before shifting the center to the positive time half, replace $A$ by
$$
          \widetilde A=\prod_{j:\sigma_j=+1}
                       (\tau_{d e_j}-\tau_{-d e_j}) A .
$$
Use a cube of side $a+2d$ and translate forward by $d$ relative to the old preparation. This bounded reading is odd in all four directions. Its spectral weight at finite energy and momentum is the old weight times
$$
 \left[\begin{cases}
    (1-e^{-2dE})^2 &\sigma_0=+1,\\
    e^{-2dE}&\sigma_0=-1
 \end{cases}\right]
      \prod_{\substack{j\ne0\\\sigma_j=+1}}4\sin^2(dp_j).
                                                                    \tag{7}
$$
Indeed the two time amplitudes are translated by $0,2d$ in the first case and the single amplitude by $d$ in the second. Spatial translations multiply amplitudes by phases. This identity holds at cutoff and passes on compact sets of finite energies and momenta. On $I$ the time factor is strictly positive. The zero set of the other factors is a countable union of planes, which carries no positive-energy weight by [the band bound (2)](WILSON_BAND_UPPER.md#1-upper-bounds). Thus the new mark sees the band. No quantitative comparison of the two weights from below is claimed. In particular the factors in (7) can make a nonzero signal very small.

## 6. An ordinary block test with a fixed budget

There is a direct way to state the remaining estimate using only translates and ordinary variances. For a mark odd in all four directions set, in a chosen direction $i$,
$$
 X_N=\sum_{j=0}^{N-1}\tau_{bj e_i} F,\qquad
 D_N=-\lim\mathbb E[X_N\,\tau_{b(2N+1)e_i} X_N],\qquad b=2a.
$$
The expectation is the ordinary Wilson expectation in the ordered limits for each $N$. Equivalently $2D_N$ is the difference between twice the variance of one block and the variance of the sum of the two blocks. Both blocks have mean zero. From (3), by reversing the first block's indices,
$$
 D_N=\int e^{-(N+3/2)y}
       \left(\frac{1-e^{-Ny}}{1-e^{-y}}\right)^2\,d\nu_i\ge0 .
$$
Consequently
$$
 \boxed{\displaystyle \sum_{N\ge1} N D_N\le260\,U.}                 \tag{8}
$$
In fact summing this inequality over the four choices of direction still costs at most $260\,U$. To see this drop $(1-e^{-Ny})^2$ in the numerator and sum the first geometric moment. The resulting weight is $e^{-y/2}/(2\sinh(y/2))^4\le y^{-4}$, so (2) applies.

For $\mu>0$ define $T_F(\mu)=\sum_{N\ge1} N e^{\mu bN} D_N$. If the spectrum seen by $F$ has $E\ge2\mu$, the same proof gives
$$
                 T_F(\mu)\le1040\,U.                              \tag{9}
$$
Indeed $e^{\mu bN}\le e^{Ny/2}$, and the geometric majorant becomes
$e^{-y/2}/[(2\sinh(y/2))^2(2\sinh(y/4))^2]\le4y^{-4}$.
Conversely if $T_F(\mu)$ is finite, the measure has no mass on $0<E\le\mu$. The geometric factor in $D_N$ is at least one and the positive series diverges pointwise there. Use Tonelli.

Thus an upper bound as in (9) for **one common positive** $\mu$ and all such marks would exclude all local signals on $(0,\mu]$ by §5. On a compatible reconstructed theory with a dense bounded local span this excludes the corresponding spectral projection. The established bound (8) only has $\mu=0$. In particular a continuous distribution of masses accumulating at zero can have finite inverse fourth moment. Even the extra summability by itself does not give a gap.

The [replay](scripts/wilson_odd_upper.py) checks the finite identities and a gapless positive series. The [Lean module](UnifiedTheory/Audit/WilsonOddUpper.lean) checks finite implications, including the two block budgets. Neither verifies the full Wilson transfer argument or establishes (9) for any positive rate.

## 7. Why the fourth power and the block budget have different meanings

A bounded example in a free field checks the obstruction. Start with a real centered Gaussian field on $\mathbb R^4$ with covariance Fourier multiplier $1/|k|_2^2$. This defines a positive covariance on smooth compactly supported smearings, since the singularity is locally integrable. In any chosen time direction its mixed representation is
$$
   \frac{d^3p}{2(2\pi)^3 r} e^{-r|t|},\qquad r=|\mathbf p|_2 ,
$$
by the one-dimensional Fourier transform of the exponential. Take an even, nonnegative smooth bump $\phi$ of integral one supported strictly inside $(-a/2,a/2)$. Smear with $g=\prod_j g_j(x_j)$ where each $g_j$ is $\phi$ or $\phi'$. The reading $F=\sin\Phi(g)$ is bounded, centered and has the selected odd signs exactly where derivatives were used.

For time direction $i$ the reflected measure of the **linear** smearing at zero gap is
$$
 d\zeta_i=e^{-ar}
   \left|\int e^{r u}g_i(u)\,du\right|^2
   \prod_{j\ne i}|\widehat g_j(p_j)|^2\,
   \frac{d^3p}{2(2\pi)^3 r}\,\delta_r(dE).
$$
This follows by multiplying the two smearings across the reflection plane. Integration by parts contributes $r^2$ for a time derivative or $p_j^2$ for a spatial derivative. If there are $m$ derivatives, then $\zeta_i(0<E\le v)\sim c_i v^{2+2m}$ with $c_i>0$, by polar coordinates and continuity of the bump transforms at zero. For the sine reading the reflected measure is
$$
  e^{-\operatorname{Var}\Phi(g)}
       \sum_{\ell\ge0}\frac{\zeta_i^{*(2\ell+1)}}{(2\ell+1)!}.
$$
Indeed the Gaussian sine covariance is $e^{-\operatorname{Var}\Phi(g)}$ times the hyperbolic sine of the cross covariance. Convolution adds joint energies and momenta. Each higher convolution on $E\le v$ costs at most the corresponding power of $\zeta_i(E\le v)$, so the first term gives the leading behavior.

One derivative gives a genuine fourth power, showing why (1) cannot be improved on reflection and cone grounds alone. Four derivatives give a tenth power with nonzero weight arbitrarily close to zero. The resulting bounded reading satisfies (2) and (8) and violates (9) at every positive rate. This is a comparison of the spectral inequalities with a different theory. It supplies no evidence that the particular Wilson coefficients produce a massless field.

As a scalar check of the tenth-power case, the [replay](scripts/wilson_odd_upper.py) uses $10y^9\,dy$ on $0<y<1$. Substituting $z=Ny$ in the exact block formula and using $1-e^{-y}\ge y/2$ gives by dominated convergence
$$
   N^8 D_N \longrightarrow
     10\int_0^\infty z^7 e^{-z}(1-e^{-z})^2\,dz
       =10\cdot7!\,(1-2/2^8+1/3^8).
$$
Thus even positivity, the fixed block budget and decay by eight powers of the block size are compatible with a gapless spectral tail.

## 8. One fair bit suffices for the remaining test

One does not need the full distribution of a continuous reading or a complete cut as the output. For $|F|\le1$ odd under all four reflections, at time displacement $t>0$ output a bit $Y_t$ with conditional mean $\mathbb E[Y_t\mid\text{field}]=F_t$, using private randomness and signs $\pm1$. It is a fair bit by any odd reflection. In direction $i$ let $I_i(t)$, in nats, denote its information about the closed opposite half of the ring in the common limits of [the local record calculation](WILSON_LOCAL_RECORD_UPPER.md). Here the notation for information is local to this section. The two bounding cuts suffice by the ordinary Markov property.

Let $m$ denote the conditional mean of this bit given the opposite half. Its information is the expectation of
$$
 \tfrac12[(1+m)\log(1+m)+(1-m)\log(1-m)]
                   \ \in\ [m^2/2,m^2].
$$
The lower bound follows by twice integrating the second derivative $1/(1-m^2)\ge1$, and the upper bound by $\log(1+x)\le x$. By conditional independence across the two cuts and reflection, $\mathbb E m^2=\int e^{-2tE}\,d\nu_i$. Thus (2) gives a bound on the information itself,
$$
 \boxed{\displaystyle
     \sum_i\int_0^\infty t^3 I_i(t)\,dt
           \le \frac{6}{16}\sum_i\int E^{-4}\,d\nu_i
           \le 1560\,a^4 U .}                                    \tag{10}
$$
The comparison holds for any compatible information limits. Alternatively the spectral integral alone supplies a continuous upper envelope at every fixed $t$. No separate assumption on the static component is needed here.

If the spectral gap is at least $2\mu$, the same bound with integrand $t^3 e^{2\mu t} I_i(t)$ costs at most $16\cdot1560\,a^4 U$, by $E-\mu\ge E/2$. Conversely finiteness of this weighted integral in one chosen direction for every such bit at one common $\mu>0$ excludes $(0,\mu]$ by the lower bound and Tonelli, then §5. This reduces the information test to single binary outputs. A bound on the integral with no exponential weight, as in (10), is consistent with the gapless example.

In fact the only private randomness needed is a fair coin on ties. Write
$$
       F=\int_0^1(1_{F>r}-1_{F<-r})\,dr .
$$
Each integrand is odd in the same four reflections and takes values $0,\pm1$. For each positive spectral projection the squared norm of the integral is at most the integral of the squared norms by Jensen. Thus some threshold sees any nonzero band. For cutoff-dependent readings choose a threshold separately at each cutoff, using a nonnegative continuous test of compact support in the surviving open energy interval and the same Jensen bound. Pass along a common extraction. This avoids any uniformity claim at a discontinuity of a limiting distribution.
