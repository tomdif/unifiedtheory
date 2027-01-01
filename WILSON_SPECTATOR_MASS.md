# Adding momentum components with two reflection directions

29 December 2026 · Proof for review · [Moment transfer](WILSON_CROSS_CLOCK_SPECTRUM.md) · [Dispersion theorem](WILSON_LATTICE_DISPERSION.md) · [Scaling limits](WILSON_CLOCK_CONE_LIMITS.md)

## 1. The cost of keeping one momentum

Use [the reflected spaces](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces). Work on the orthogonal complements of the ordinary translation-invariant sectors. Write $t$ for the time axis, $x$ for one spatial axis, $d=t+x$ for the diagonal clock. Put
$$
   y=\sinh^2(E_t/2),\qquad Y=\sinh^2(E_d/2),\qquad
   u_x=\sin^2(p(x)/2),\qquad \Phi(m)=\sqrt{1+2m}-1.
$$
Momentum is measured for the indicated lattice translations. In particular $E_d$ is for the step of length $\sqrt2$. Infinite energies can be left at $+\infty$.

Fix a Borel restriction $B$ on the momenta of **only the spectator axes** perpendicular to $t,x$. The following implications concern vanishing spectral projections, without any density assumption:
$$
 \begin{aligned}
    y\ge m\text{ over }B
      &\ \Longrightarrow\quad
       Y\ge 2m+\sin^2(p'(t-x)/2)\text{ over }B\\
      &\ \Longrightarrow\quad
       y\ge u_x+\Phi(m)\text{ over }B .                            \tag{1}
 \end{aligned}
$$
Here $m\ge0$. Use first the second row of [the clock table](WILSON_CROSS_CLOCK_SPECTRUM.md#2-two-choices-of-coordinates) with $a=2\operatorname{arsinh}\sqrt m$, $h=2$. Then use the first row, dropping the nonnegative diagonal momentum contribution and taking $a=2\operatorname{arsinh}\sqrt{2m}$, $h=1$. The second gain is $2\sinh^2(a/4)=\cosh(a/2)-1=\Phi(m)$. Spectator-dependent bounds follow by rational cuts. The displayed loss obeys
$$
               m=\Phi(m)+\Phi(m)^2/2,\qquad
                        m-m^2/2\le\Phi(m)\le m .                   \tag{2}
$$

For example let $m_B,M_B$ be the respective infima of $y,Y$ on this restriction and $l_B$ the infimum of $y-u_x$. Use $+\infty$ for an empty finite-energy restriction. Taking successive lower cuts in the two directions gives
$$
       2m_B\le M_B\le 2m_B+m_B^2,\qquad
                       \Phi(m_B)\le l_B\le m_B.                    \tag{3}
$$
For the upper bound on $M_B$ use $y\ge u_x+\sqrt{1+M_B}-1$. Thus either both clocks have a positive-energy gap on these momentum restrictions or neither does. This does not assume that the two reflected Hilbert spaces have been identified by a relative rotation of angle $\pi/4$.

## 2. Iteration in four dimensions

Let $m_0\ge0$ be any lower bound on $y$ on the positive spectrum. With $u_i=\sin^2(p_i/2)$ for the three spatial axes define
$$
         m_j=u_{i_j}+\Phi(m_{j-1}),\quad j=1,2,3
$$
for any permutation $i_1,i_2,i_3$ of these axes. At step $j$, $m_{j-1}$ depends only on earlier coordinates, hence is an admissible spectator bound in (1). It follows that
$$
        \boxed{\displaystyle y\ \ge\
           \max_{i_1,i_2,i_3}\left[
              u_{i_3}+\Phi\!\left(u_{i_2}+\Phi\!\left(
                              u_{i_1}+\Phi(m_0)\right)\right)\right].}  \tag{4}
$$
The order with the largest $u$ last and the smallest first attains the maximum. Indeed for $v\le w$ and $h\ge0$, $w+\Phi(v+h)\ge v+\Phi(w+h)$ since $\Phi$ has slope at most one. Later applications are increasing, so successive adjacent exchanges prove the assertion.

In particular with $m_0=0$, at every lattice coefficient,
$$
          y\ge\max_i u_i,\qquad
          y\ge\sum_i u_i-\left(\sum_i u_i\right)^2 .                \tag{5}
$$
The second inequality uses (2) in the two steps with a possible loss. For general $m_0$, with $H=m_0+\sum_i u_i$, the loss from $H$ is at most $3H^2/2$. Thus the leading comparison has the Euclidean coefficient one simultaneously in the three components. The second bound of (5) alone would be poor at large angles. The full bound (4) remains positive away from zero momentum.

## 3. What the lower edge does under a change of clock

Let $\gamma_t$ be the infimum of positive finite energies of the ordinary time transfer and $\gamma_d$ the corresponding infimum for the diagonal time transfer. By (3) without spectator restrictions,
$$
 2\operatorname{arsinh}\!\left(\sqrt2\sinh(\gamma_t/2)\right)
             \le \gamma_d
             \le 2\operatorname{arcosh}\!\left(\cosh^2(\gamma_t/2)\right).
                                                                    \tag{6}
$$
Both sides are $\sqrt2\,\gamma_t+O(\gamma_t^3)$ as $\gamma_t\to0$. The step length accounts for the factor $\sqrt2$. The same statement holds after any common restriction of spectator momenta. A strictly positive lower bound on $\gamma_d$ would therefore suffice for the positive lower edge at fixed spacing. The inequalities also allow both infima to be zero.

More precisely take any sequence of these theories and any $D\to\infty$. Define the infima with spectator restrictions possibly varying along the sequence. If $D\gamma_t$ remains bounded then
$$
       D\gamma_d/\sqrt2-D\gamma_t=O(D^{-2}),\qquad
           2D\sqrt{l_B}-D\gamma_t=O(D^{-2}).
$$
Use $\gamma_t$ for the restricted infimum in these formulas. The second follows from (3), the definition $m_B=\sinh^2(\gamma_t/2)$ and (2), including at zero. Conversely boundedness of either comparison quantity on its own forces bounded $D\gamma_t$ by the same inequalities. This relates infima of the full finite-energy supports in the infinite-volume reflected theories. Passing equality of infima to a hierarchy reconstructed from limiting correlation functions could fail if the corresponding weight disappears.

