# Detecting an oscillating signal with a time-invariant statistic

29 December 2026 · Finite analytic proof for review · [Wilson application](WILSON_INVARIANT_THERMAL_TESTS.md) · [Scalar gradient assumption](WILSON_STATIC_GRADIENT_RATES.md) · [Checks](scripts/wilson_static_orbit_checks.py) · [Finite arithmetic](UnifiedTheory/Audit/WilsonStaticOrbitBounds.lean)

## 1. A finite statement

Take the ordinary Wilson measure at any coupling with periodic time length $m$, $16\mid m$, $m\ge2^{28}$, on any finite spatial torus as in [the transfer construction](WILSON_INFINITE_TRANSFER.md). For a real symmetric gauge-invariant reading $|f|\le1$ of two cuts put
$$
       f_j=f(X_{j-m/8},X_{j+m/8}),\qquad
       D_f=\operatorname{Cov}(f_0,f_{m/2}).
$$
In fact the proof only requires time stationarity and the two reflection properties in §2. Time is written modulo one in continuous profiles and modulo $m$ for the lattice steps. Use
$$
   n=256,\qquad r=2^{-24},\qquad w=r/128,\qquad
   a=2/(1+\cos(\pi/8)),\qquad
   V(t)=1+T_n(a(1+\cos(2\pi t))-1),\qquad K=V/\int_0^1 V .
$$
Here $T_n$ is the first-kind Chebyshev polynomial. Form the profile in the space $\mathcal P_n$ of **real** trigonometric polynomials of degree at most $n$,
$$
                   p(t)=\frac1m\sum_{j=0}^{m-1} K(t-j/m)f_j .
$$
Give this space the norm in $L^2[0,1]$. Define
$$
        B_f=\sup_H\operatorname{Var} H(p)
$$
over real 1-Lipschitz functions on this space invariant under a shift by $1/m$ and under reflection $t\mapsto-t$. These statistics are functions of just 513 real Fourier coordinates. They are invariant under **every lattice time shift**, time reflection and time-cycle center flip. They inherit any simultaneous spatial invariance of $f$.

The assertion is
$$
      \boxed{\quad D_f\ge10^{-20}\qquad\Longrightarrow\qquad
                                      B_f\ge 2^{-256} .\quad}        \tag{1}
$$
The variance is in the actual periodic law. Neither the transfer ground state nor a rate for a nonzero time frequency enters the statistic. A linear time average alone could discard an oscillation of unknown phase. The extra test below uses occurrences of two crossings with a specified separation.

## 2. Two consequences of the transfer

For a real reading $A$ supported in a symmetric arc of radius $l$ ticks, invariant under reversal about its center, one has at every integer $2l\le j\le m-2l$,
$$
    \mathbb E A_0 A_j\ \ge\ \mathbb E A_0 A_{m/2}
                          \ \ge\ (\mathbb E A_0)^2 .                \tag{2}
$$
We only need readings of spatial cut variables invariant under independent gauges, translated together in $A_j$. To verify the signs, subtract the mean and integrate each arc with the centered insertion into its endpoint kernel $M$. It is symmetric by reversal. In a real Haar transfer basis the covariance is
$$
    \frac1{\operatorname{Tr} T^m}
       \sum_{u,v} |M_{uv}|^2 r_u^{j-2l} r_v^{m-j-2l},
$$
where $r_u$ are the nonnegative transfer eigenvalues. The midpoint minimum follows by pairing $(u,v)$ with $(v,u)$ and taking the geometric mean. The formula applies by bounded kernel integration with positive gap lengths, which suffice here. In particular it applies to $f$ at every relative offset in the open middle half of the ring. It will also apply to a nonlinear reading of many cuts within a larger arc.

## 3. A short effective arc

For $d(t,0)\ge1/16$ on the unit circle, $0\le V(t)\le2$, and everywhere $V\ge0$ with maximum at 0. The Fourier coefficients of a nonnegative polynomial are bounded in modulus by its mean. Consequently
$$
       \sup K\le2n+1,\qquad
       \sup_{d(t,0)\ge1/16} K(t)
           \le 4(2n+1)e^{-n\operatorname{arcosh}(2a-1)}
             <2^{-132}=:\tau .                                    \tag{3}
$$
Indeed $V(0)\ge\frac12 e^{n\operatorname{arcosh}(2a-1)}$. For the final comparison $\operatorname{arcosh}(2a-1)>.39$ suffices. The sampled weights sum to one at every real shift by the degree bound, so $|p(t)|\le1$. Sampled and continuous mean squares of any polynomial in $\mathcal P_n$ agree since $m>2n$.

Let $\mu=\mathbb E f_0$ and $\sigma^2=\mathbb E(p(0)-\mu)^2$. In the covariance of $p(0),p(1/2)$ the two weights within $1/16$ of their respective centers contribute at least $(1-\tau)^2 D_f$ by (2). Remaining covariances have magnitude at most one. Under the antecedent of (1) this gives
$$
         \sigma^2\ge D_f-4\tau,\qquad \sigma>2^{-34}.
$$
Use the real polynomial $Y=(p-\mu)/\sigma$, its average $b_0=\int Y$ and its norm $R=\|Y\|_2$. Thus $\mathbb E R^2=1$ and $\mathbb E b_0=0$. Both $b_0,R$ are invariant and $1/\sigma$-Lipschitz in $p$. If either variance is at least $1/256$ then (1) follows at once.

## 4. An event that must occur but misses some offsets

In the remaining case $\mathbb E R>\sqrt{255/256}>7/8$. By Chebyshev, $R\ge3/4$ and $|b_0|\le1/4$ hold together with probability at least $1-1/4-1/16>2/3$. Fix a sign $\epsilon=\pm1$ such that, for $Z=\epsilon Y$,
$$
                   \max Z\ge3/4,\qquad \min Z\le1/4
$$
has probability at least $1/3$. This follows by $\sup |Y|\ge R$ and the average bound. For a level $u$ uniform in $[3/8,5/8]$ the expected circle length of $\{|Z-u|\le w\}$ is at most $8w$ for each profile. Some fixed $u$ therefore gives probability at least $1/3-16w/r>1/8$ of the above range and band length at most $r/2$ together.

For every lattice point $j$ define
$$
 A_j=\min\left(1,\
        \frac{(\max_{d(t,j/m)\le r} Z(t)-u)_+}{w},\
        \frac{(u-\min_{d(t,j/m)\le r} Z(t))_+}{w}\right).
$$
On the good profiles a passage from $u-w$ to $u+w$ staying in their closed band exists by continuity, and has length at most $r/2$. The windows containing that passage have center set of length at least $3r/2$. At least $rm$ grid centers qualify since $m\ge2^{28}$. Translation invariance gives
$$
                          \mathbb E A_0\ge r/8=2^{-27}.             \tag{4}
$$
For every profile a positive $A_j$ requires a level point of $Z=u$ within $r$ of $j/m$. A nonconstant trigonometric polynomial of degree $n$ has at most $2n$ such points by multiplication by the $n$th power of the circle coordinate. A constant profile gives $A_j=0$ throughout.

Consider the invariant readings
$$
                   H_y=\frac1m\sum_j A_j A_{j+y}.
$$
Every offset with $H_y>0$ lies within $2r$ of one of at most $(2n)^2$ ordered level-point differences on the unit circle. Thus their fraction among all offsets is at most $(2n)^2(4r+1/m)$. Take the interval of offsets with $13/32\le y/m\le19/32$, of fraction at least $3/16$. As
$$
                   3/16-(2n)^2(4r+1/m)>1/16 ,
$$
averaging over the fields shows there is one deterministic $y$ in this interval with $\Pr(H_y=0)\ge1/16$. The order of these operations matters. No choice of offset using the measured configuration will be used in (2).

## 5. Reflection gives a conflicting lower bound on the mean

Define $A_j^\circ$ by retaining in the polynomial for $A_j$ only the $f_i$ with $d(i/m,j/m)\le1/16+r$. Keep the same deterministic $\mu,\sigma,u,\epsilon$. In its entire evaluation window the omitted weights have mass at most $\tau$ by (3). Hence
$$
          0\le A_j^\circ\le1,\qquad |A_j-A_j^\circ|\le\tau/(\sigma w).
$$
This reading is reversal invariant since $f$ is symmetric, the kernel is even, and the maximum and minimum use the whole symmetric window. Its arc radius is at most $(3/16+r)m$ rounded up, so (2) applies at the selected $y$. Using (4) we get
$$
        \mathbb E H_y=\mathbb E A_0 A_y
                 \ge (\mathbb E A_0)^2-4\tau/(\sigma w)
                 > 2^{-55}.
$$
Together with the missing-offset probability this gives $\operatorname{Var}H_y\ge2^{-114}$. Finally $H_y$ is unchanged by a shift or by reflection, the latter replacing the offset by its negative. For any two profiles,
$$
      |H_y(p)-H_y(p')|\le\frac{2}{w\sigma}\|p-p'\|_\infty
                  \le\frac{2\sqrt{2n+1}}{w\sigma}\|p-p'\|_2 .
$$
The last factor is below $2^{71}$ by Fourier Cauchy–Schwarz. Scaling by $2^{-71}$ gives (1). This step uses the global polynomial for the invariant statistic. Only the comparison to a product of means used the local truncation.

The proof supplies a particular family for the supremum in (1). It does not establish the required small invariant variances in the large physical Wilson boxes.
