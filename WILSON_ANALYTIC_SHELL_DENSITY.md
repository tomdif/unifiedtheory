# Joint analyticity on a mass shell of one reading

29 December 2026 · Proof for review · [Mellin estimate](WILSON_NULL_MOMENTUM_MELLIN.md) · [Consequences](WILSON_ONE_READING_THRESHOLD.md)

## 1. Statement at fixed invariant mass

Use $\nu,\mu=e^{-lE}\nu,\sigma_i$ after removing energy zero as in [the Mellin estimate](WILSON_NULL_MOMENTUM_MELLIN.md#1-exact-identity-after-positive-time). Define a finite positive measure on invariant masses by
$$
                 \tau=m_*\mu+\sum_{i=1}^3 m_*|\sigma_i| ,
$$
using the respective formula for $m$ in each clock. Let $E_m(p)=\sqrt{m^2+|p|^2}$ for $p\in\mathbb R^3$. Then the first measure in the coordinates $(m,p)$ has the form
$$
           \boxed{\displaystyle d\mu=f_m(p)\,d^3p\,d\tau(m)}        \tag{1}
$$
at positive energy. For $\tau$-almost every $m$, $f_m$ is nonnegative and real analytic on $\{p:E_m(p)>0\}$, and there is an absolute $C$ such that for all multi-indices $\alpha$,
$$
          |\partial^\alpha f_m(p)|\le
                  C^{|\alpha|+1}|\alpha|!\, E_m(p)^{-3-|\alpha|}.  \tag{2}
$$
Consequently the measure either vanishes on that conditional mass or has strictly positive density almost everywhere on it. The undamped $\nu$ has the same conditional expression with the density multiplied by $e^{lE_m(p)}$. These statements do not require that the marks become point fields.

## 2. Bounds in the pure coordinate directions

Disintegrate over $m$ first using $\tau$, then in each direction over the spectators $s$ as in [the conditional argument](WILSON_NULL_MOMENTUM_MELLIN.md#3-a-density-in-rapidity-on-each-conditional-line). At almost every $m$ the first conditional measure $\omega$ has mass at most one, each of the three other conditional measures has variation at most one, and the line conclusions there hold simultaneously. When $m=0$ the exceptional lines with both spectators zero carry no weight of $\omega$, by the transverse argument there. We may put their conditional density identically zero when needed.

Fix $p_0$ with $R=E_m(p_0)>0$ and the ball $B=B(p_0,R/8)$. Here $7R/8\le E_m(p)\le9R/8$. On a nonexceptional line parallel to axis $i$ write $t=p_i$, $E=E_m(p)$. Its density relative to $dt$ is
$$
                        h(\log(E+t))/E .
$$
For complex increments $|z|\le R/16$ around any such $t$ in $B$, use
$$
      E(z)=E\sqrt{1+(2tz+z^2)/E^2},\qquad
      r(z)=\log(E+t)+\int_0^z\frac{dw}{E(w)} .
$$
The perturbation under the square root is bounded by $2/14+1/14^2<1/4$. Thus $|E(z)|\ge R/2$ and $|\Im r(z)|\le1/8<\theta/2$ with $\theta=\pi/4$. This construction avoids dividing a small perturbation by $E+t$ near a null ray. On the real interval it is the correct continuation since the derivative of $\log(E+t)$ is $1/E$.

By [the Fourier bound (3)](WILSON_NULL_MOMENTUM_MELLIN.md#2-from-integer-powers-to-imaginary-powers), $h$ in this smaller strip is bounded by $2\|\beta\|_{\rm TV}/(\pi\theta)$ for the conditional partner $\beta$. Cauchy's formula bounds the $j$-th derivative of the line density by
$$
                      C R^{-1}\,j!(16/R)^j\|\beta\|_{\rm TV}.
$$
Integrate on the line segment in $B$ of length at most $R/4$ and then in the spectator measure. The integral of the conditional variations of $\beta$ is at most one. In the sense of distributions each pure derivative on $B$ is therefore a finite measure obeying
$$
              \|\partial_i^j\omega\|_{\rm TV(B)}
                         \le C j!(16/R)^j\qquad(j\ge0).             \tag{3}
$$
This follows by integration by parts against compactly supported smooth functions on the open ball. No density in the spectators has been assumed.

## 3. From three pure derivatives to all mixed derivatives

For each integer $N\ge4$ use a smooth cutoff $\chi_N$ in $B$, between zero and one and equal to one on $B(p_0,R/16)$, with
$$
                \|\partial_i^j\chi_N\|_\infty\le(C N/R)^j,
                                      \qquad 0\le j\le N .
$$
For instance convolve the indicator of $B(p_0,3R/32)$ with $N$ copies of a smooth probability mollifier supported in a ball of radius $R/(64N)$. Put each derivative on a different factor and use its $L^1$ norm.

The Fourier transform of $\omega_N=\chi_N\omega$ is bounded by one. Applying (3) and the distributional product rule to $\partial_i^N\omega_N$ gives a total variation bound $(C N/R)^N$. Choose the largest component of $\xi$ to conclude
$$
                  |\widehat{\omega_N}(\xi)|
                     \le\min\{1,(C N/(R|\xi|))^N\}.
$$
Take $N=k+4$. For every multi-index of order $k$ the inverse Fourier integral for the derivative is absolutely convergent. Splitting the radial integral at $C N/R$ bounds it by a constant times $(C N/R)^{k+3}$. Since $(k+4)^{k+3}\le C_1^{k+1}k!$ for an absolute $C_1$, these are the required bounds on $B(p_0,R/16)$. All the continuous representatives agree wherever their underlying measures agree. Increasing $k$ gives a smooth density there for the original $\omega$. Varying $p_0$ proves (1) and (2). Measurable joint representatives can be obtained by taking limits of convolutions of the conditional measures with a common smooth approximate identity, setting the density to zero on the exceptional masses and at the removed point.

The factorial derivative bound gives a convergent Taylor expansion on a neighborhood of every point, by the remainder estimate on a smaller ball. The domain is connected in three spatial dimensions, also for $m=0$ after the origin is removed. A nonzero real analytic function on a connected open set has a Lebesgue-null zero set. For example at each zero some finite directional derivative is nonzero by the identity principle. On a sufficiently small box it stays nonzero and the zero set on each line parallel to that direction has one-dimensional measure zero. Take a countable cover. Nonnegative continuous representatives and (1) now give the final assertion.

The proof controls the dependence on momentum, with a finite but possibly singular reference measure in invariant mass. It gives no lower bound on the smallest mass carried by $\tau$ or by the positive marginal of $\mu$.

