# A bounded resampling experiment on a thin shell

28 December 2026 · Analytic proof for review · [Signed boundary law](WILSON_BALL_BOUNDARY_LAW.md) · [Mixed differences](WILSON_BALL_MIXED_DIFFERENCES.md) · [Checks](scripts/wilson_shell_resampling_checks.py)

## 1. The required square-root response

Assume the [critical ratios](WILSON_BALL_BOUNDARY_LAW.md#1-a-signed-limit). Fix $0<t<1$ and put
$$
 T_z=R^2\sum_{i:\;||x_i-z|/R-1|<t}Q_i,\qquad
 L_R(s)=\frac1W\sum_z\left\langle Z_z h,
                         \frac{sT_z}{1+sT_z} Z_z h\right\rangle .
$$
Here $x_i$ is the midpoint in ticks, $Z_z=2A_z(1+A_z)^{-1}$, and periods allow the shell and its translates without competing images. For $|h|\le1$ each reading $Z_z h$ has absolute value at most four. The numerator is the sum of half mean square changes of those readings under ordinary resampling on the shell for an exponential time of mean $s$ with rate $R^2$ per link. Use the conditional prediction defining $Z_z h$ at each end. Then
$$
 0\le L_R(s)\le1,\qquad
 \boxed{\displaystyle\liminf_{s\downarrow0}
          \frac{\liminf_{R\to\infty}L_R(s)}{\sqrt s}
                                  \ \ge\ \frac3{\sqrt8}.}           \tag{1}
$$
The order is essential. At each fixed mesh the derivative at zero is finite. If the shell is replaced by the exterior at distance greater than $(1+t)R$, the normalized response tends to zero for every fixed $s$ by [exterior localization](WILSON_BALL_MIXED_DIFFERENCES.md#2-exterior-localization).

## 2. Proof

The upper bound follows from $Z_z^2\preceq A_z$. Let $w$ be a fixed radial Lipschitz profile, piecewise smooth with support compactly inside the open shell in radius units. Put $Y=Z_z h$, $A_z(w)=R^2\sum_i w_{zi}Q_i$. For large $R$ every nonzero weight belongs to a shell link. For every reading $g$, two elementary squares give
$$
 \|Y-g\|^2+s\langle g,T_z g\rangle
    \ge2\langle Y,A_z(w)h\rangle-\|A_z(w)h\|^2
                    -s^{-1}R^2\sum_i w_{zi}^2 E_i(h).
$$
Pair $Y-g$ with $A_z(w)h$ and $Q_i g$ with $w_{zi}Q_i h$. Minimize over $g$, sum and divide by $W$. The [boundary law and overlap bound](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form) give
$$
 \liminf_R L_R(s)\ge
 \frac1I\left( 2\int_U w-\tfrac12\int_{\partial U}w
                    -\tfrac18\int|\nabla w|^2-s^{-1}\int w^2\right). \tag{2}
$$
Use $\ell=\sqrt{s/8}$ and $w=-\ell\chi(r)\exp(-|r-1|/\ell)$ with fixed radial cutoff $\chi$ equal to one near the sphere and supported inside the shell. Write $A=|\partial U|=12I$. The bulk linear term is $O(\ell^2)$. The surface gain is $A\ell/2$ and each quadratic cost is $A\ell/8+o(\ell)$ by $r=1+\ell y$ and $\int_{\mathbb R}e^{-2|y|}dy=1$. This gives $3\ell+o(\ell)$ in (2), proving (1).

## 3. A spectral consequence with a bounded cutoff

Let $\nu_R$ be the sum of the spectral measures of $T_z$ on $Z_z h$ divided by $W$. It has total mass at most one. For $N>1$ the bounded multiplier
$$
 f_N(x)=\frac1\pi\int_{1/N}^1\frac{s x}{1+s x}\frac{ds}{s^{3/2}}
       =\frac2\pi\sqrt x\left(\arctan\sqrt x-\arctan\sqrt{x/N}\right)
$$
is nonnegative and at most $\sqrt x$. Equation (1) and Fatou's lemma on each fixed time interval give
$$
 \liminf_{N\to\infty}\frac1{\log N}
     \liminf_R\int f_N\,d\nu_R\ \ge\ \frac3{\pi\sqrt8}.
$$
Indeed below a sufficiently small fixed $s_0$ use any smaller constant in (1) and integrate $ds/s$. Thus even the half moment of the shell rate diverges in the critical regime. This statement neither exchanges the limits nor identifies individual high eigenvalues.

On the [nested bare cubes](WILSON_BARE_BALL_PAIRS.md), the same lower bound holds restricting to centers whose entire shell and ball fit in the larger cube. The omitted terms in $L_R(s)$ are bounded by the omitted $\sum_z\langle h,A_z h\rangle/W$, tending to zero by the strip estimate. Therefore the behavior in (1) is compatible with the small-box calculation. To use it as an obstruction to criticality one would need an upper estimate on actual physical sequences. The shell rate is a resampling parameter, distinct from physical energy.
