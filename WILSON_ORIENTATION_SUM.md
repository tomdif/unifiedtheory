# Absolute summability of Wilson correlations that distinguish orientations

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Diagonal source estimate](WILSON_SOURCE_LIMIT.md) · [Four transfers](WILSON_ODD_UPPER.md) · [Numerical checks](scripts/wilson_orientation_sum.py) · [Record](data/wilson_orientation_sum.json)

Here is a stronger consequence of the quadratic source upper bound. A bounded Wilson reading even under each coordinate reflection and odd under one fixed exchange of axes has **absolutely summable ordinary correlations on a four-dimensional grid**. The sum of its four inverse fourth energy moments is finite. Despite the symmetry restriction, every surviving positive-energy band of a local reading is visible in this class. The proof also identifies an ordinary variance test equivalent to absolute summability for fully even readings, including those with no distinguished orientation.

## 1. Setup and monotonicity

Use the ordinary isotropic four-dimensional $SU(2)$ Wilson action with the ordered mesh and volume limits, one-reference pressure, diagonal transfer and translation hypotheses of the [source estimate](WILSON_SOURCE_LIMIT.md). Write $a$ for the side of a supporting cube in physical units and $b=2a$ for the **physical grid step**. Take a real bounded mark $F$, centered in its ordinary law, even in all four coordinates. Work on a common extraction of its translates and the four transfer readings. Set
$$
 R(z)=\lim\mathbb E[F\,\tau_{bz}F],\qquad U=R(0),\qquad
 B_N=N^{-4}\lim\operatorname{Var}\!\left(
             \sum_{z\in\{0,\ldots,N-1\}^4}\tau_{bz}F\right).
$$
The limits are at each fixed $z,N$. Allow a possible residual static component. By the [ordinary coordinate transfers and momentum bound](WILSON_ODD_UPPER.md#2-an-ordinary-variance-with-four-transfer-expansions), for $z_i\ne0$,
$$
 R(z)=\int e^{-(|z_i|-1/2)y}
              e^{i\theta\cdot z_{\perp i}}\,d\nu_i,\qquad
 y=bE,\quad\theta=b\mathbf p,\quad|\theta_j|\le y .                 \tag{1}
$$
The measures include zero energy and have total masses at most $U$. The half-step leaves a positive free gap, removing any contact term between the marks. It is important here that all reflection signs are positive.

For side lengths $\mathbf n$ on the grid put
$$
 B(\mathbf n)=\sum_{z\in\mathbb Z^4} R(z)
            \prod_{j=1}^4(1-|z_j|/n_j)_+,\quad
 H_m(x)=\sum_{|r|<m}(1-|r|/m)e^{irx}
       =\frac1m\left|\sum_{j=0}^{m-1}e^{ijx}\right|^2 .
$$
Counting pairs gives $B(N,N,N,N)=B_N$. Increasing just $n_i$ removes the unknown $z_i=0$ slice in the difference. Formula (1) and $H_m\ge0$ give monotonicity in that length. In particular $B_N$ increases from $B_1=U$. For the change $n_i=N\to2N$ the increment is exactly
$$
 \int 2\sum_{r=1}^{2N-1}
 \left[(1-r/(2N))_+-(1-r/N)_+\right]e^{-(r-1/2)y}
                  \prod_{j\ne i}H_{n_j}(\theta_j)\,d\nu_i .       \tag{2}
$$

## 2. A summable low-energy bound

When $0\le y\le1/(2N)$ and $m=N$ or $2N$, the $m$ phases defining $H_m(\theta_j)$ lie within $1/2$ radian of their midpoint. Projecting the sum onto the midpoint direction gives $H_m(\theta_j)\ge m\cos^2(1/2)\ge 3N/4$. For $1\le r\le N$ the bracket in (2) equals $r/(2N)$ and the exponential is at least $1/2$. Thus the increment for axis $i$ is at least $(27/256)N^4\nu_i\{0\le y\le1/(2N)\}$. Double the four sides in succession to obtain
$$
 \boxed{\displaystyle
     \sum_i N^4\,\nu_i\{0\le bE\le1/(2N)\}
                     \le10(B_{2N}-B_N).}                         \tag{3}
$$
Unlike an upper bound on each scale separately, the right side telescopes.

Let $B_\infty=\sup_N B_N$. If $B_\infty<\infty$, (3) first excludes every static atom. For $0<y\le1/2$ choose the largest power of two $N$ with $N\le1/(2y)$. Then $y^{-4}\le256 N^4$. Apply (3) on the dyadic sequence, and charge all $y>1/2$ against total mass. This proves
$$
 \boxed{\displaystyle
     \sum_i\int (bE)^{-4}\,d\nu_i
                \le2560(B_\infty-U)+64U .}                        \tag{4}
$$
In particular every fixed limiting reading with bounded $B_N$ has $\nu_i(0<E\le v)=o((bv)^4)$, by absolute continuity of the integral in (4). The proof gives a quantitative tail from (3) by starting the dyadic sum at any larger power of two.

This is also a bound on the **absolute** ordinary susceptibility. On a shell $\|z\|_\infty=r\ge1$ there are $(2r+1)^4-(2r-1)^4=64r^3+16r\le80r^3$ sites. At each site use (1) in any direction of maximal displacement, so
$$
 \sum_z |R(z)|\le U+80\sum_i\int
                 \sum_{r\ge1}r^3 e^{-ry/2}\,d\nu_i
       \le U+C\sum_i\int y^{-4}\,d\nu_i .                          \tag{5}
$$
For instance $r^3 e^{-ry/4}\le (12/e)^3 y^{-3}$ and $\sum_{r\ge1}e^{-ry/4}\le4/y$. Conversely $\sum_z|R(z)|$ bounds every $B_N$. Consequently bounded normalized cube variance, finite inverse fourth moments including exclusion of the static component, and absolute summability are equivalent under (1). In that case $B_\infty=\sum_z R(z)$ by dominated convergence.

## 3. Application to the Wilson source

Suppose $|F|\le1$ and exchanging two axes negates $F$. Its mean is zero by symmetry. Write $W_N$ for the sum in the definition of $B_N$. On the limiting law the [source estimate](WILSON_SOURCE_LIMIT.md) bounds
$$
    \log(\mathbb E e^{h W_N}\,\mathbb E e^{-h W_N})\le C N^4 h^2
$$
for small real $h$, uniformly in $N$. The log product is the log moment generating function of $W_N-W_N'$ for an independent copy $W_N'$. Its coefficient of $h^2$ at zero is $\operatorname{Var} W_N$. Taking $h\to0$ at fixed $N$ gives $B_\infty\le C$. Thus (3)–(5) apply. By a finite sum they also apply to the difference of any all-even reading and its average over permutations. Indeed each permutation is a product of transpositions, and subtracting successive permuted readings writes the difference as a sum of transposition-odd readings. The triangle inequality for the ordinary standard deviation bounds the normalized cube variance.

## 4. Every positive band has an orientation witness

Fix time axis 1 and a particular exchange $S$ of axes 1 and 2. Suppose a bounded local reading has nonzero limiting reflected mass on a band $I\subset(0,\infty)$. One may take a smaller compact band of positive mass. A time translation or positive padding of a finite extent multiplies the finite-energy weight by a strictly positive factor. Place the mark against the time wall after enclosing it in a site-centered cube. Use a common extraction for the finitely many marks below.

Decompose into the sixteen coordinate reflection parities. At least one component has mass in $I$ by the triangle inequality for the band projection. For every coordinate $j$ with **negative** sign apply $\tau_{d e_j}-\tau_{-d e_j}$ with $d>0$ fixed, using matching tick rounding. Enlarge the support cube by $2d$ and move its center forward in time by $d$. As in [the parity argument](WILSON_ODD_UPPER.md#5-every-surviving-band-has-a-witness-in-the-class-of-2), a spatial difference multiplies the weight by $4\sin^2(dp_j)$, and the temporal factor is $(1-e^{-2dE})^2$ if a time difference is applied or $e^{-2dE}$ otherwise. The spatial zero sets are unions of planes of zero positive-energy mass by [the energy-weighted momentum density](WILSON_BAND_UPPER.md). Thus an all-even $A$ retains positive mass.

Now split $A$ into $(A-SA)/2$ and $(A+SA)/2$. If the first has positive mass it already has the desired sign. Otherwise the second, denoted by $C$, has positive mass. It is invariant under $S$. On $C$ apply the second-difference combination
$$
          \tau_{d e_1}+\tau_{-d e_1}
                 -\tau_{d e_2}-\tau_{-d e_2}.
$$
Again enlarge the cube and advance the preparation by $d$. The mark is even in all four coordinates, and $S$ negates it. Its spectral **amplitude** multiplier is
$$
  1+e^{-2dE}-2e^{-dE}\cos(dp_2)
             \ge (1-e^{-dE})^2>0\quad(E>0).                      \tag{6}
$$
The time shifts are $0,2d$, and the spatial shifts are prepared at time $d$. Translation of the transfer amplitudes proves (6) at the regulator and hence on compact finite bands. Rescaling by a fixed bound on the mark preserves nonzero mass. No diagonal spectral expansion of the new vector is used.

It follows that excluding a common positive energy interval for all these orientation witnesses would suffice for all bounded local readings, under the usual common extraction and dense reconstruction hypotheses. Equation (4) controls the total weight they can carry near zero. It still allows a small signal at every scale.

For clarity one can test the remaining issue entirely in ordinary two-point functions. For each such $F$,
$$
             \sum_{r\ge1}r^3 R(r e_1)<\infty .
$$
The terms are nonnegative by (1). With an additional factor $e^{\mu b r}$, finiteness at a common $\mu>0$ would exclude $0\le E\le\mu$ by Tonelli. Conversely a common spectral gap $m>\mu$ gives finiteness by the geometric series. The absolute summability proven here supplies no positive exponential factor. The [compact scalar comparison](WILSON_ODD_PRESSURE_TEST.md) explains the danger of inferring a gap from finite pressure and polynomial estimates.

The [finite checks](scripts/wilson_orientation_sum.py) verify the grid pair counts, phase bounds, spectral filter and sharp distinction between polynomial and exponential summability. The [Lean file](UnifiedTheory/Audit/WilsonOrientationSum.lean) checks finite scalar and summation steps. Neither verifies the analytic source estimate or reconstructs a continuum theory.

## 5. A gapless reading with exactly the required lattice symmetries

The scalar comparison can test this particular sign, too. Use [the compact scalar, §6](WILSON_ODD_PRESSURE_TEST.md#6-a-bounded-local-reading-odd-in-all-four-directions), with stiffness $\kappa/D^2$. The softened version of §8 gives the same bounded-reading limits. Use instead the weight
$$
          g=(\partial_1^2-\partial_2^2)
                    \prod_{j=1}^4 \varphi(x_j)
$$
with the same even bump of integral one, and take the sine of the local linear smearing. The lattice sum of the sampled $g$ vanishes exactly by exchange of coordinates. Its first moments vanish by the four even parities. Thus the additive constant and harmonic slopes still disappear. In the softened variant the local mark can be set to zero on failure of closedness in the supporting cube. This preserves all the signs. The sine is even under coordinate reflections and odd under the exchange of 1 and 2.

Write $V_g$ for the variance of the limiting Gaussian linear smearing. With axis 1 as time, the linear spectral density in the scalar proof now has the extra factor $(r^2+p_2^2)^2$ multiplying the density for the undifferentiated product of bumps, where $r=|\mathbf p|=E$. This follows by integrating the two derivatives by parts. The angular mean of $(1+\omega_2^2)^2$ on the unit two-sphere is $1+2/3+1/5=28/15$. The other factors tend to one apart from $d^3p/[2\kappa(2\pi)^3r]$. Integrating $r^5$ and using the same positive sine series as in the scalar proof gives
$$
          \nu_F(0<E\le v)
              \sim \frac{7 e^{-V_g}}{90\pi^2\kappa}\,v^6 .         \tag{7}
$$
The higher convolutions are of smaller order. For either other choice of time outside the exchanged pair, the extra factor is $(p_1^2-p_2^2)^2$, again giving $O(v^6)$. The linear smearing therefore has finite inverse fourth moments in all directions. Its ordinary correlations are absolutely summable by the shell argument (5), as are those of the sine.

Even the quadratic source estimate for this fixed mark and arbitrary real coefficients holds in the limiting scalar law. Indeed let $X$ be the finite vector of translates of the linear smear, with covariance $\Sigma$. Its operator norm is bounded by the absolute sum of the linear correlations, independently of the chosen finite grid subset. Let $Y$ be an independent copy and write $A(X)=\sum_i h_i\sin X_i$. Jensen bounds the desired exponential moment by $\mathbb E\exp(A(X)-A(Y))$. Use $X_t=X\cos t+Y\sin t$. The derivative $X'_t$ has covariance $\Sigma$ and is independent of $X_t$. Write the difference as the negative integral of $\nabla A(X_t)\cdot X'_t$ from zero to $\pi/2$, apply Jensen in normalized time and use the conditional Gaussian exponential moment. This bounds the log by $\pi^2\|\Sigma\|\sum_i h_i^2/8$. Thus for this mark a quadratic source bound, absolute summability and a gapless tail coexist. Its law is a scalar comparison, and no conclusion about the presence of such a tail in Wilson theory follows.
