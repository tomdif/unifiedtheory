# A necessary spatial correlation for very slow resampling modes

28 December 2026 · Conditional argument for review · [Single ball](WILSON_BALL_RESPONSE_CRITERION.md) · [Small-box calibration](WILSON_BARE_BALL_RESPONSE.md) · [Finite checks](scripts/wilson_ball_response_checks.py)

## 1. The shape of the obstruction

Use the single-ball geometry and operators on the ambient Wilson torus, now writing $A_z$ for the profile at each center, $B$ for the full generator scaled by $R^2$ and $p(x)=(1-|x|^2)_+$. Put $I=\int p$, $M=\int p^2=I/2$, $J=\int|\nabla p|^2=8I$ and $S=\sum_x p(x/R)$. For any real $|h|\le1$ define
$$
   Z_z h=2A_z(1+A_z)^{-1}h,\qquad D_z(h)=\langle h,Z_z h\rangle/2 .
$$
This $Z_z$ denotes the response operator, with **no** floor. Its value is twice the difference between the initial reading and its conditional prediction after the exponential-time update. In particular $|Z_z h|\le4$. The time variable is a resampling clock.

For a fixed vector $t\ne0$, round $Rt$ to an integer displacement and average over the signed permutation orbit of that displacement, denoting a draw by $u$. Define the correlation
$$
 Y_Z(t)=\mathbb E_u\sum_z\langle Z_z h,Z_{z+u}h\rangle,\qquad
   r(t)=\frac{\int\nabla p(x)\cdot\nabla p(x-t)\,dx}{J}.
$$
Use periods large enough that the profiles have no competing periodic images. Consider
$$
   W=\sum_z\langle h,A_z h\rangle=S\langle h,Bh\rangle>0,\qquad
   q=\frac{\|Bh\|^2}{\langle h,Bh\rangle},\qquad D=\sum_z D_z(h).
$$
Suppose $R\to\infty$, $q$ remains bounded, and $2D/W\le1+\kappa+o(1)$ for some $\kappa\ge0$. Then
$$
 \boxed{\displaystyle
   \left|\frac{Y_Z(t)}W-r(t)\right|
     \le q+2\kappa+
       (1+\sqrt{1+q/2})\sqrt{q/2+2\kappa}+o(1).}                   \tag{1}
$$
In particular as $q,\kappa\to0$ the normalized correlation is forced at every fixed displacement. At $t=(1,1,0,0)$ it must tend to
$$
                          r(t)=\frac12-\frac5{3\pi}<-0.0305.        \tag{2}
$$
This is a signed inner product of predicted changes of the same observable on two regions. It is not a physical glueball correlation.

## 2. Proof of rigidity

Write $X=\sum_z\|A_z h\|^2$ and let $Y_A(t)$ be the analogous pair sum using $A_z$. The [overlap estimate (5)](WILSON_BALL_RESPONSE_CRITERION.md#3-summing-the-translated-operators) gives
$$
  X\le W+(M+o(1))R^4\|Bh\|^2+o(W).
$$
Apply the same upper bound to the sum and difference of the two translated profiles, averaging over $u$. Divide by two. Then
$$
     X\pm Y_A(t)\le(1\pm r(t))W+
                (M\pm M_t+o(1))R^4\|Bh\|^2+o(W),                 \tag{3}
$$
where $M_t=\int p(x)p(x-t)\,dx$ satisfies $0\le M_t\le M$.

To justify this use the orbit-averaged profile autocorrelation in the [coefficient matching argument](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms). The added directional squares there have a common coefficient computed **after** averaging. The orbit makes the averaged derivative matrix scalar and the two cofacial overlaps independent of direction. The first-difference estimates hold also for these Lipschitz profiles by taking both sphere crossing layers and Taylor expanding on their complement. Rounding the displacement changes the limiting integrals by $o(1)$. Both signed profiles are nonzero and compactly supported for $t\ne0$, giving strict loss at every nonzero macroscopic shift. The upper bound uses neither a positive integral nor nonnegative profile values. This proves (3).

The pointwise spectral identities for $x\ge0$ give
$$
 \begin{aligned}
   X-3W+4D&=\sum_z\big\langle h,
                     A_z(A_z-1)^2(1+A_z)^{-1}h\big\rangle\ge0,\\
   U:=\sum_z\|(A_z-Z_z)h\|^2&\le X-3W+4D,\qquad
                 \sum_z\|Z_z h\|^2\le W .
 \end{aligned}
$$
The second line uses $x/(1+x)\le1$ for the first bound and $4x/(1+x)^2\le1$ for the second. Therefore $X/W\ge1-2\kappa-o(1)$ and $U/W\le q/2+2\kappa+o(1)$. Use both signs of (3) to bound $|Y_A/W-r(t)|$ by $q+2\kappa+o(1)$. Replacing the two factors successively costs at most $(\sqrt X+\sqrt W)\sqrt U$ by Cauchy–Schwarz. This proves (1). The estimates are uniform in $h$ under the stated ratio bound.

For (2) slice the lens of the two unit balls perpendicular to the displacement, writing $s=|t|$. By symmetry and the mean squared radius $3(1-x^2)/5$ of a transverse three-ball,
$$
     r(t)=\frac8\pi\int_{s/2}^1 (1-x^2)^{3/2}
                    [x^2-sx+3(1-x^2)/5]\,dx\qquad(0<s\le2).
$$
For $s=\sqrt2$ put $x=\cos\theta$. The integral becomes that of $\sin^4\theta(1-\tfrac25\sin^2\theta-\sqrt2\cos\theta)$ from 0 to $\pi/4$. The fourth and sixth sine powers integrate to $3\pi/32-1/4$ and $5\pi/64-11/48$ respectively, and the last term costs $1/20$. This gives (2).

## 3. A two-ball sufficient condition at physical length

Here is a way to use the negative sign without first assuming a global bound on $D/W$. Keep the other assumptions of [the single-ball criterion](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement), with $3a+2\le r/2$ for the larger geometry, where $r$ here denotes the physical reference period. Use centers displaced by $(R,R,0,0)$. On the reference cube let $h$ be a real reading of absolute value at most one on the **union** of the two free cubes and its plaquette collar. Put
$$
 \begin{gathered}
    D_*=(D_1+D_2)/2,\qquad V_*=(V_1+V_2)/2,\qquad
    Y_*=\langle Z_1 h,Z_2 h\rangle,\\
    \tau=3/200,\qquad K_*=(1+10^{-4})\pi^2/3 .
 \end{gathered}
$$
The subscripts index the two centers, with $V_j$ the mean conditional variance on omitting just the corresponding cube. A sufficient estimate for some fixed $\eta>0$ is
$$
   \boxed{\displaystyle
     \bar D_*-\frac{\tau}{4}\bar Y_*+\eta\bar V_*
                  \le K_*R^6\max_i\bar E_i+o(1).}                   \tag{4}
$$
Take public mixtures as in the single-ball criterion, and maximize over all links in the union. The two conditional predictions in $Y_*$ may be measured with independent runs started from the same configuration. **No Wilson estimate (4) at physical radius has been established.** The allowed coefficient is slightly larger because this statistic includes the correlation. The sign of the cross term matters.

For proof apply the same finite minimax and transfer as for [the single-ball experiment](WILSON_BALL_RESPONSE_CRITERION.md#2-moving-the-test-to-all-translates). The positive deficit given the collar is bounded by $1+4\tau+\eta$, since each response is bounded by 4, and multiplying $h$ by the indicator of that conditional deficit being positive restricts every term to the same event. Average the transferred inequality over the rotations and reflections of the **whole pair** and sum over translations. This shares the total weight equally between the four directions even though the pair itself has less symmetry. Thus
$$
    D-\frac{\tau}{4}Y_Z(t)+\eta\sum_z V_z(h)
              \le\frac{K_*}4 R^4\langle h,Bh\rangle+n\,o(1),        \tag{5}
$$
where $n$ is the ambient site count and $t=(1,1,0,0)$.

Without assuming any bound on $q$, Young's inequality in the same successive replacements gives
$$
        Y_A(t)\ge Y_Z(t)-\tfrac{\tau}2(X+W)
                                      -(X-3W+4D)/\tau .
$$
Combine with the plus sign in (3). In the lower bound on $X+Y_A$ the coefficient of $X$ is $1-\tau/2-1/\tau<0$, so insert the upper bound on $X$ and use $M+M_t\le2M$. With (5) this yields
$$
 \begin{split}
   (1+\tau/2+1/\tau+o(1))M R^4\|Bh\|^2
    &\ge \left(-r(t)-\tau-\frac{2\cdot10^{-4}}\tau-o(1)\right)W\\
    &\qquad +\frac{4\eta}{\tau}\sum_z V_z(h)-n\,o(1).
 \end{split}
$$
The coefficient of $W$ has limiting value greater than $0.00216$. Since $I/M=2$, the scaled dissipation coefficient can be taken as $c=0.00006$. As in [the stationary argument](WILSON_BALL_RESPONSE_CRITERION.md#4-removing-the-stationary-contribution), the variance sum excludes a residual atom and the wave argument gives a conditional mass at least $\sqrt{0.00004}/a$.

## 4. Scope

Even at the threshold, an individual mode test at one center would miss the spatial constraint in (1). For example, at $q\le10^{-4}$ and $\kappa\le10^{-5}$ the right side of (1) is below $.017+o(1)$, so $Y_Z(1,1,0,0)/W$ must be below $-.0135+o(1)$. This implication concerns the stipulated ratios. It does not assume that arbitrary failure of a proposed gap estimate automatically produces those ratios. The standalone physical implication of (4) only requires its own stated assumptions.
