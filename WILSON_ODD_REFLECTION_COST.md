# Lower bounding the negative parity gap by a ground-state ratio

28 December 2026 · Conditional Wilson reduction · [Two positivity properties](WILSON_REFLECTION_MATRICES.md) · [Skew kernels](WILSON_SKEW_TRIANGLE.md) · [Even convolution argument](WILSON_EVEN_FOLD_DEFECT.md)

## 1. A finite inequality

At the two site walls perpendicular to $y$, use the unit vacuum $\Psi$ and the matrix fields $\Psi_w$ of the first link. Write $q_w=\|\Psi_w\|_2$ for the Hilbert–Schmidt norm and $\lambda_w=\|\Psi_w\|$ for the operator norm. Define
$$
     \kappa=\int_{\lambda_w>0}
                 \frac{\operatorname{Tr}\Psi_w^3}{\lambda_w}\,dw,
         \qquad 0<\kappa\le\int q_w^2\,dw=1 .                       \tag{1}
$$
Equivalently, sample $w$ with its stationary vacuum law $q_w^2\,dw$, then sample a singular value with probability proportional to its square. The expected ratio of the sampled value to the largest one on that fiber is $\kappa$.

Let $\Delta_0$ and $\Delta_\perp$ be the one-step gaps for $1-T$ in the neutral spaces with respectively all three momenta zero and **only the two transverse momenta zero**. Let $\Delta_-$ be the one-step gap on all neutral states odd under $R_y$ with $p_y=0$. Then
$$
  \boxed{\displaystyle
   \Delta_-\ \ge\
   \frac{(1-1/\sqrt2)^2\,\kappa}
             {2(\Delta_0^{-1/2}+\Delta_\perp^{-1/2})^2}
          \ \ge\ \kappa\,\Delta_\perp/100 .}                       \tag{2}
$$
The convention for an empty test space or a pure nullspace is one for a one-step gap. These inequalities apply at every finite Wilson coefficient under the ordinary lattice conditions of the first link.

Indeed take a unit positive-eigenvalue state $A$ in the tested odd space, choosing a definite transverse momentum. Its matrix field is skew. Apply [the triangle estimate (1)](WILSON_SKEW_TRIANGLE.md#1-the-estimate) and take $L^2(dw)$ norms of the fiberwise Hilbert–Schmidt distances. Minkowski followed by the two Rayleigh bounds gives
$$
 (1-1/\sqrt2)\sqrt\kappa
 \le \||A|_{\rm entry}-\Psi\|_2+\|(A^*A)^{1/2}-\Psi\|_2
 \le \sqrt{2(1-\lambda)}
                     (\Delta_0^{-1/2}+\Delta_\perp^{-1/2}).
$$
The products and roots are taken **fiberwise** and $\lambda$ here is the transfer eigenvalue. This proves (2) since $\Delta_\perp\le\Delta_0$ and $(1-1/\sqrt2)^2/8>1/100$. Longitudinal translations generally move the two walls defining the operator modulus. This is why the second gap in (2) cannot just be replaced by $\Delta_0$ in this argument.

An alternative replaces $(1-1/\sqrt2)^2\kappa$ in the first bound by
$$
       \kappa_S=\int_{\{q_w>0\}}
                    M_{S_w}^2/(16q_w^2)\,dw ,
$$
using any measurable field of the nonnegative symmetric contractions of [the weighted triangle estimate](WILSON_SKEW_TRIANGLE.md). A third option integrates the squared right side of (5) there. The choice can depend on $\Psi$ without knowing $A$.

## 2. An implication on three-dimensional cuts

Use the parameters $P,Q,d,B,\delta,t$ of the [even convolution argument](WILSON_EVEN_FOLD_DEFECT.md#1-a-test-confined-to-one-reflection-parity). Keep its invariant grid, $G_0(s_+)\ge100\delta$ and $G_E(4t)\ge Q$. At $s_+=3B/4$ let $G_\perp(s_+)$ be the scaled limiting lower gap corresponding to $\Delta_\perp$. The following additional test suffices for the same neutral gap conclusion:
$$
             \kappa_*>0,\qquad
             \kappa_* G_\perp(s_+)\ge600\delta,\qquad
             \kappa_*=\liminf_{\rm mesh}\kappa(s_+).                \tag{3}
$$
The $G_0(s_+)$ hypothesis is automatic from (3) since $\kappa_*\le1$. Indeed $n(1-e^{-E/n})$ tends to $E$ with $n$ ticks per scaled unit at fixed scaled energy, and diverges along any sequence $E\to\infty$. Thus (2) gives $G_-(s_+)\ge6\delta$, exactly the single-endpoint version of the required odd test. The analogous use of the weighted version needs $(\liminf \kappa_S)G_\perp(s_+)\ge48\delta$ with a positive first factor.

The only direct moving spectral test in (3) concerns the **longitudinal line**. The two moving transverse directions entered through the two moduli. This is a different set of sufficient inputs from [the earlier short-axis line](WILSON_TWO_LENGTH_FOLD.md). It is not known that (3) holds in the ordered limit. The [circle example](WILSON_SKEW_POWER_KERNEL.md) shows why positive semidefiniteness and pointwise positivity alone give no uniform lower bound on the factor. In particular each sharp-cut quantity may have singular dependence on the mesh even at fixed physical lengths.

