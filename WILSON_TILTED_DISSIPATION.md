# Translating an interval inequality with an exponential weight

27 December 2026 (New York) · Proof for review · [Bridge test](WILSON_BIASED_BRIDGE.md) · [Tests and sharpness](WILSON_BRIDGE_THRESHOLDS.md)

## 1. A weighted sum of local inequalities

Use the notation of [the bridge test](WILSON_BIASED_BRIDGE.md). Fix $0<s<\theta$. Suppose $h$ is a real reading bounded by $H$ on a long finite grid of full spatial cuts, with support confined to sites in a finite interval $J$. The grid extends by at least $n+2$ sites beyond each end of $J$. Let $g_i=D_i h$, $u_i=e^{si}g_i$, extending both by zero off $J$. Put
$$
      E=\sum_i\|u_i\|^2,\qquad R_d=\sum_i\langle u_i,u_{i+d}\rangle.
$$
For $d\ge2$ we have $R_d\ge0$. Indeed nonneighbor resampling projections commute by the circular Markov property, so each inner product before weighting is a squared norm.

Apply (2) there on each interval of interior sites $a+1,\ldots,a+n$ meeting $J$, with weight $e^{2sa}$. Extra variables of $h$ exterior to this interval and its pins can be generated from those pins and an independent seed. For fixed seed we have a test on the pinned interval. The interior projections only change interior cuts and agree with the long-grid projections after this substitution. Integration in the seed proves applicability with the one error $H^2\epsilon$ per interval. For gauge-invariant tests use the kernel on the cut orbits, since the conditional exterior law depends only on the pin orbits. Equivalently for the pure Wilson spatial cuts the kernel is invariant under independent gauge transformations on each pin.

Define
$$
   v_i=w_i e^{-si},\quad A_d=\sum_{i=1}^{n-d} v_i v_{i+d},\quad
   B=\sum_{i=1}^n e^{-2si}w_i,\quad
   \Delta=H^2\epsilon\sum_{a:\,[a+1,a+n]\cap J\ne\varnothing} e^{2sa}.
$$
Expanding the weighted local inequalities gives
$$
     A_0 E+2\sum_{d=1}^{n-1} A_d R_d\ \ge\ B E-\Delta.             \tag{1}
$$
Two coefficient properties determine the estimate:
$$
          0\le A_d\le A_1\ (1\le d<n),\qquad
   \frac{A_0-B}{A_1}=
      p e^{-s}+q e^s=\frac{\cosh(\theta-s)}{\cosh\theta}.            \tag{2}
$$
For the first, $v$ is log-concave as a geometric tilt of a positive concave sequence, hence unimodal. Any two nonempty strict superlevel sets are nested integer intervals. Their intersection size after shifting one to the left by $d\ge0$ is nonincreasing with $d$. To see this, the smaller initially fits in the larger and once it ceases to fit only the trailing overlap shrinks. Integrating over both levels gives the claim. For the identity multiply (1) in the bridge test by $w_i e^{-2si}$ and sum, keeping both orientations of the cross term. Here $A_1>0$ uses $n\ge2$.

## 2. Decay rate independent of the window length

The quadratic form needed to propagate heat to the right is
$$
        Q_s(h)=\sum_{i,j}e^{2si}\langle D_i h,D_j h\rangle
                       =E+2\sum_{d\ge1}\cosh(sd)R_d.
$$
Multiply (1) by $\cosh(s)/A_1$. This matches the coefficient of $R_1$ exactly and for $d\ge2$ the new coefficients are at most $2\cosh(sd)$. All those terms have the right sign. It follows that
$$
     Q_s(h)\ \ge\ \lambda_s E-\frac{\cosh s}{A_1}\Delta,\qquad
     \lambda_s=1-\frac{\cosh s\,\cosh(\theta-s)}{\cosh\theta}
                =\frac{\sinh s\,\sinh(\theta-s)}{\cosh\theta}.      \tag{3}
$$
Apply the entire proof to the reflected grid for propagation to the left. The underlying conditional law and test class are reflection invariant. It would be enough to assume the local inequality also for the reversed weights.

## 3. Finite ends and the order of limits

Take the long grid to include $-M-n-4,\ldots,M+n+4$, fitting in half the period. Use equal rates one only on $-M,\ldots,M$. Suppose $h_t=S_t h_0$ with $|h_0|\le H$, supported in $[-b,b]$ for a fixed integer $b$ and $M>b+2$. This heat is the average of products of $P_i$ acting successively on the initial reading, in the order of rings of independent rate-one Poisson clocks at the active sites. In particular $|h_t|\le H$. Updating a site outside the current support leaves the reading unchanged. Updating inside can add only the two immediate neighbors. Hence $J=[-M-1,M+1]$ suffices throughout.

For either inactive endpoint $\pm(M+1)$ the corresponding derivative norm is at most
$$
                    H\,\frac{t^{M-b+1}}{(M-b+1)!}.
$$
Indeed reaching the right endpoint requires an ordered sequence of rings at $b,b+1,\ldots,M$ after the reading starts. The expected number of such sequences is the simplex volume displayed above without $H$, and the analogous statement holds to the left. On all realizations with no such sequence the residual is exactly zero. Use the Hilbert contraction of $D_i$ and average.

Use $E(t)$ of §1 on **all** sites, including inactive ends. Differentiation gives $E'=-2Q_s$ plus the two omitted columns for $j=\pm(M+1)$ in $2Q_s$. In absolute value the latter are bounded by
$$
      4H^2(2M+3)e^{2s(M+1)}\,\frac{t^{M-b+1}}{(M-b+1)!}.
$$
For $0\le t\le 2\sqrt M$ this tends to zero faster than any inverse power of $M$. The same is true for $\Delta$ provided $M$ grows sufficiently slowly. For instance require $\epsilon\le e^{-(2s+2)M}$ by bounding $M$ by $\lfloor\log(1/\epsilon)/(2s+2)\rfloor$ for nonzero small errors, and also by $\lfloor P/(10\ell)\rfloor$. These upper bounds tend to infinity in ordered lower limit. Default choices where the grid is too short or the error too large are immaterial.

Thus (3) and integration yield
$$
          E(t)\le e^{-2\lambda_s t} E(0)+O(M^{-3})
                    \qquad(0\le t\le 2\sqrt M).
$$
This proves both directions of (4) in [the mass application](WILSON_BIASED_BRIDGE.md#2-from-an-exponentially-weighted-derivative-to-the-physical-mass). Offsetting the weight origin by any fixed number just multiplies the error by a fixed factor. The Poisson estimate also controls the omissibility of the inactive endpoints required in that application.
