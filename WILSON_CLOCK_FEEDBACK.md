# A local inequality for the curvature of a thermal trace

27 December 2026 (New York) · Proof for review · [Centered motion](WILSON_CENTERED_ARC_MOTION.md) · [Clock reweighting](WILSON_CLOCK_VARIANCE.md) · [Application on one box](WILSON_ONE_SPATIAL_BOX.md)

## 1. A bound using only nearby curvatures

Use a fixed spatial box, the ordinary periodic transfer, and the physical trace limits of the [centered motion estimate](WILSON_CENTERED_ARC_MOTION.md#1-estimate-near-the-middle-of-a-ring). Write $Y(t)=\log\sum_i e^{-tE_i}$ above the Perron level, with the energies in physical units. At a fixed time $t$ and $0<r\le1/32$, assume the earlier trace bound down to $rt/32$ and put
$$
      V(t)=t^2Y''(t),\qquad W=\sup_{|v/t-1|\le10r}V(v),
      \qquad L=128\sqrt{r^{-2}+W}.
$$
For a time $v$ in $|v/t-1|\le1/(4L)$ take rings at that time with $16\mid s$, and use even $l_s$ with $l_s/s\to1/2-r$. Let $D_r(v)$ be the mesh lower limit of the covariance supremum of a symmetric gauge-invariant reading bounded by one on cuts $(0,l_s)$ with the same reading a half-period later. Test functions are chosen before passing to the limit.

Suppose $D_r(v)\le d\le10^{-12}$ on a dense subset of that interval. Then
$$
          \boxed{\displaystyle
               V(t)\le10^{11}d\,(r^{-2}+W).}                       \tag{1}
$$
It is enough to assume this bound for one measured separation $g_s=s/2-l_s$ **no larger** than the indicated one, rounding the other separation outwards as needed. Indeed a shorter observed arc inside a longer one can be simulated by independent conditional bridges on the two opposite arcs. Center the shorter arcs inside the longer ones using the even parity. Symmetry is preserved. See [the finite comparison](WILSON_SHORT_CUT_SIGNS.md#2-extracting-both-tests-from-one-pair-of-arcs).

The factor multiplying $d$ uses neither the size of $Y$ nor its slope. The contribution from curvatures in a larger interval can be used repeatedly, since the same statement concerns each of those curvatures. The earlier trace bound only needs to be finite at each fixed box.

## 2. A clipped spectral comparison

Fix a tested $v$ and write $a=v/t$. The region within relative distance $8r$ of $v$ is within relative distance $10r$ of $t$ since $1/(4L)\le r/512$. Choose an even positive integer $u_s$ with $u_s/s\to1/L$. All the lags $l_s-u_s,\ldots,l_s$ fall in the [motion bound (1)](WILSON_CENTERED_ARC_MOTION.md#1-estimate-near-the-middle-of-a-ring) for sufficiently fine meshes. Thus
$$
         \limsup_{\rm mesh}\|\mu_{l_s}-\mu_{l_s-u_s}\|_{\rm TV}
                 \le\frac{13\sqrt W}{2L}<\frac18 .
$$
The factor $1/2$ converts bounded real tests to TV.

The [balanced comparison (1)](WILSON_LAG_BALANCE.md#1-a-clipped-second-moment) applies at these two lags. To verify the extension from the quarter lag there, for any $l<s/2$ the centered kernel $A=(f-\mu_l f)K_l$ has opposite covariance
$$
       \frac1{z(s)}\sum_{i,j} |A_{ij}|^2
                                  \lambda_i^{s/2-l}\lambda_j^{s/2-l}.
$$
The diagonal sum, Cauchy–Schwarz and the sign of the centered likelihood give precisely the same likelihood comparison at $l$. At $l-u_s$ use bridge inclusion. The two logistic multipliers have ratio equal to a constant times $\lambda_i^{u_s}$, so the two numerators in the sign argument are again proportional. All lengths in the comparison are positive integers.

For $X_i=tE_i$ and probabilities $p_{at}(i)=e^{-aX_i-Y(at)}$ there is therefore a center $m_a$ with
$$
  \mathbb E_{p_{at}}\tanh^2\big(a(m_a-X_i)/(2L)\big)\le21d .
$$
Indeed the overlap is at least $7/8$ and $16/(7/8)^2<21$. Pass the bounded estimates and the balancing zero to the physical limit along a subsequence realizing the covariance lower limit. Tightness from the earlier trace gives bounded balancing centers and the zero is unique by strict monotonicity. The same reasoning extends the inequality by continuity to all $a$ in the interval. This uses no continuity of the statistical supremum.

## 3. Removing the clip

Since $a\ge1/2$ the elementary inequality $|\tanh(y/2)|\ge\min(1,|y|)/3$ gives
$$
       \mathbb E_{p_{at}}\min\{1,(X-m_a)^2/(2L)^2\}
                               \le\epsilon,\qquad \epsilon=189d .
$$
Use [the clock reweighting proof §§3–4](WILSON_CLOCK_VARIANCE.md#3-reweighting-on-a-short-interval) with its scale parameter equal to $2L$. Its interval is exactly $[1-h,1+h]$ for $h=1/(4L)$. The argument moves continuously from one endpoint to the other. As long as the two laws are within TV $1/4$, their intervals of radius $(2L)/4$ about the respective centers overlap by the clipped estimate. Truncating the square root of the exponential tilt within distance $2L$ of the first center and using both laws on the complement bounds the root distance by $26\sqrt\epsilon<1/4$. Thus there is no first exit. The endpoint affinity is at least $1-338\epsilon$.

The inverse squared affinity equals $\mathbb E\cosh(h(X-X'))$ for independent $X,X'$ at the center clock, and is at least $1+h^2V(t)$. It is at most $1+4\cdot338\epsilon$. Consequently
$$
      V(t)\le 4\cdot338\cdot189\cdot16 L^2 d,
        \qquad
         4\cdot338\cdot189\cdot16\cdot128^2=66985132032<10^{11}.
$$
This proves (1). The interval of times matters because a clipped moment at one time alone may miss an extremely rare collection of high energies.
