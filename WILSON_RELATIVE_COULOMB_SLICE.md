# Injectivity and the gauge differential on a relative Coulomb section

27 December 2026 (New York) · Proof for review · [Entry to the section](WILSON_COMPATIBLE_WILSON_FRAMES.md) · [Volume](WILSON_RELATIVE_GAUGE_JACOBIAN.md)

## 1. A small form bound for the link list

Use the [operators, line norm and powers](WILSON_RELATIVE_COULOMB_OPERATORS.md) with unweighted sums. Work on the convex set
$$
               \mathcal D=\{X\in\mathcal H:[X]_\beta\le M\}.
$$
All the statements in this note hold also with $2M$ in place of $M$. For real vertex functions $\theta,\psi$ zero on the boundary and any one color component $X^c$,
$$
  \boxed{\displaystyle
   h\left|\sum_{e=xy\in F} X^c_e\,\theta_x(\psi_y-\psi_x)\right|
              \le C B^{-1/125}\|d_0\theta\|\,\|d_0\psi\| .}          \tag{1}
$$
The same holds if $\theta_y$ replaces $\theta_x$, by the extra cost $C h M\|d_0\theta\|\|d_0\psi\|$. The sum in (1) includes **all directions** with the indicated color. The result extends by bilinearity to fixed componentwise products such as those from quaternion multiplication.

In fact let $H=1-\Delta/16$ and $L_N=\sum_{j=0}^{N-1}H^j/16$. Since $d_0^*X=0$,
$$
                 X=d_1^*d_1 L_N X+H^N X .
$$
By [the smoothing bound (6)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails) the last component costs at most $C h m M N^{-3/16}$ times the two derivative norms, using Dirichlet Poincaré on $\theta$. For the first, $\|d_1 L_N X\|_\infty\le C N M$ by the substochastic kernel on each component. The link list $\theta_x(\psi_y-\psi_x)$ vanishes on boundary tangential edges. Its curl contains only products of ordinary differences. Indeed subtract $\theta$ at the initial face vertex in each of the four terms and use zero curl of the gradient. Each remaining difference of $\theta$ uses at most two face edges. Consequently the absolute sum of these curls costs $C\|d_0\theta\|\|d_0\psi\|$. This proves (1) since
$$
                  h M(N+m N^{-3/16})\le C B^{-1/125}
$$
by the chosen powers. This cancellation allows $h m M$ itself to grow.

## 2. Uniqueness

Suppose $X,X'\in\mathcal D$ and $g_x\exp(h X_e)=\exp(h X'_e)g_y$ at every free link with $g=1$ on the boundary. Then
$$
   (d_0 g)_e=h(g_x X_e-X'_e g_x)+O(h M |(d_0 g)_e|).
$$
To verify it, compare the two exponentials with arguments $h g_x X_e g_x^{-1}$ and $h X'_e$ after right multiplication by $g_x^{-1}$. Their difference is $\exp(h X'_e)(g_y-g_x)g_x^{-1}$. The log chart is uniformly Lipschitz here, and subtracting the argument difference from the exponential difference costs $C h M$ times that difference in norm. This gives the formula.

Pair it in real quaternion coordinates with $d_0 g$ and sum. In both main terms replace $g_x$ by $g_x-1$ since $X$ and $X'$ are orthogonal to zero-boundary gradients. Estimate (1) now bounds the main pairing by $C B^{-1/125}\|d_0g\|^2$. The error is absorbed as well. Thus $d_0 g=0$ and $g=1$, hence $X=X'$. In particular no other interior gauge copy in this convex set changes the conditional density there.

## 3. Gauge Jacobian

For an unscaled list $a=hX$ write $\mathcal L(a)$ for the link-diagonal map
$$
          v_e\longmapsto (d\exp)_{a_e}(v_e)\exp(-a_e).
$$
It is the integral of $\operatorname{Ad}_{\exp(t a_e)}$ from zero to one. In particular its determinant per link is $(\sin |a_e|/|a_e|)^2$ and its operator norm is at most one. Let
$$
   (D(a)\theta)_e=\theta_x-\operatorname{Ad}_{\exp a_e}\theta_y,\qquad
   T(a)=-\mathcal L(a)^{-1}D(a),\qquad
   \mathcal M(a)=\Delta_0^{-1/2}d_0^* T(a)\Delta_0^{-1/2}.
$$
The sign makes $T(0)=d_0$, $\mathcal M(0)=1$. With $\operatorname{ad}_{a_e}v=2 a_e\times v$, the expression
$$
       (T(a)\theta)_e=
         \mathcal L(a_e)^{-1}(\theta_y-\theta_x)
                                      +\operatorname{ad}_{a_e}\theta_y
$$
is exact, since $\mathcal L(a_e)\operatorname{ad}_{a_e}=\operatorname{Ad}_{\exp a_e}-1$. Thus
$$
      (T(a)\theta)_e=(d_0\theta)_e+
              a_e\times(\theta_x+\theta_y)+O(|a_e|^2 |(d_0\theta)_e|).
$$
Sandwich the middle term by the matrices in $\mathcal M$, apply (1) and use the isometry $d_0\Delta_0^{-1/2}$ on the last term. We obtain
$$
                \boxed{\ \|\mathcal M(hX)-1\|_{\rm op}
                                     \le C B^{-1/125}.\ }             \tag{2}
$$
In particular $\det\mathcal M>0$ and the gauge and slice directions have a nonsingular combined differential. Neither (1) nor (2) requires differentiating a choice of frames across samples.

