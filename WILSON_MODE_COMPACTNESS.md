# Finite mode approximation with arbitrary Wilson exterior dependence

28 December 2026 (New York) · Proof for review · [Conditional variance](WILSON_CONDITIONAL_WILSON_VARIANCE.md) · [Coefficient limits](WILSON_EXTERIOR_COEFFICIENT_LIMITS.md)

## 1. A conditional compactness estimate

Take the four-dimensional $SU(2)$ Wilson law, $B=\sqrt b\le m\le B^{1+1/2000}$, all periods greater than $400m$. Use the links $F$ touching the interior cube $I$ of side $m$ and the [smooth relative mode readings](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition) $f_a$. Use the fixed trigonometric basis with the prescribed discrete polarization rotation. For a fixed $N\ge2$ let $f^{(N)}$ list all these readings with $|q_a|\le N$. Write
$$
                \mathcal D_B(u)=\frac{m^2}{b}\,\mathbb E|\nabla_F u|^2 .
$$
Consider real readings $|u|\le1$, smooth in $F$, invariant at $I$, with any measurable dependence on all exterior variables $Y$. There exist measurable functions $H_Y:\mathbb R^{k_N}\to[-1,1]$, $k_N=\dim f^{(N)}$, of Lipschitz constant at most $C N$ such that
$$
   \boxed{\displaystyle
         \|u-H_Y(f^{(N)})\|_2^2\le
                    \frac C{N^2}\mathcal D_B(u)+o_N(1).}             \tag{1}
$$
Here $C$ is absolute and $o_N(1)$ tends to zero uniformly in the reading for fixed $N$ as $B\to\infty$. The choice of $H_Y$ can depend on the reading. A fixed finite list of deterministic functions of these modes with bounded exterior coefficients then suffices to achieve any fixed accuracy for readings with bounded $\mathcal D_B$. The exterior coefficients cannot be dropped from this assertion.

## 2. The auxiliary observation

Use the [good exteriors and restricted joint law](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law), with conditional expectation $\mathbb E_*$, scaled relative Coulomb coordinates $X$, auxiliary observation $z$, and
$$
       \kappa=B^{-1/50},\qquad C_\kappa=(\Delta+\kappa)^{-1},\qquad
       J=\kappa\Delta C_\kappa,\qquad Z=J^{1/2}(z-\mathbb E_* z)
$$
on the divergence-free space. Write $u_Y(X)$ for the restriction to the section, $\bar u(z)=\mathbb E_{\mu_z}u_Y$, with $\mu_z$ the posterior in the restricted joint law. Let
$$
                A_Y=\mathbb E_*\|\nabla_{\mathcal H}u_Y\|^2 .
$$
At every good exterior the [variance proof §2](WILSON_CONDITIONAL_WILSON_VARIANCE.md#2-proof) gives
$$
   \mathbb E_*|u_Y-\bar u|^2\le C\kappa^{-1} A_Y,\qquad
            \mathbb E_*|\nabla_z\bar u|^2\le C A_Y .
$$
Indeed the derivative estimate there is in the squared norm with matrix $C_\kappa^{-1}\succeq\kappa$, with upper bound $C\kappa^2$ times the expected $C_\kappa$ gradient cost. Use $C_\kappa\preceq\kappa^{-1}$. The section energy comparison and the conditional mass $1-O(B^{-\infty})$ of the restricted law give
$$
       \int_{\rm good} A_Y\,d\mathbb P(Y)
                    \le \frac{1+o(1)}{m^2}\mathcal D_B(u).
$$
This uses interior invariance and differentiates the restriction at fixed exterior. No cutoff derivative of $u$ is needed.

Let $P$ be the orthonormal row map selecting the modes in $f^{(N)}$ in the ordinary link basis of $\mathcal H$, put $\tau=1/N$, and observe
$$
                  y=P Z+\tau G,\qquad G\sim\gamma_{k_N}
$$
independently of the restricted joint law before the observation. The conditional density of $Z$ at fixed $y$ on the same convex support now has negative log Hessian bounded below by $\tfrac12\,1+\tau^{-2}P^*P$ by [the smoothed curvature bound](WILSON_SMOOTHED_WILSON_CONVEXITY.md#1-lower-bound-on-the-observation-domain). Apply [the convex variance bound](WILSON_CONVEX_QUADRATIC_SCORES.md#1-variance-inequalities) at fixed $y$, after a linear change of variables, and integrate in $y$. With $h_Y(y)=\mathbb E_*[\bar u\mid y]$ including the independent noise,
$$
    \mathbb E_*|\bar u-h_Y(y)|^2\le C\,\mathbb E_*
          \left(\tau^2|P\nabla_Z\bar u|^2+
                         |(1-P^*P)\nabla_Z\bar u|^2\right).
$$

Since $J^{-1}=\Delta^{-1}+\kappa^{-1}$, its norm on the low modes is at most $C m^2$ and on all the others at most $C(m^2/N^2+\kappa^{-1})$ by the sine spectrum. The projections commute with $J$ in the sense that the selected subspace reduces it. Transforming $\nabla_Z\bar u=J^{-1/2}\nabla_z\bar u$ therefore gives
$$
       \mathbb E_*|\bar u-h_Y(y)|^2\le C(m^2/N^2+\kappa^{-1}) A_Y .
$$
Define $H_Y(v)=\mathbb E_G h_Y(v+\tau G)$. Jensen at fixed $Z$ gives the same estimate for $\bar u-H_Y(PZ)$. The bound $|h_Y|\le1$ and differentiation of the Gaussian convolution along a unit vector give $\operatorname{Lip}(H_Y)\le \tau^{-1}\mathbb E|G_1|\le N$. This Lipschitz bound is independent of the number of selected coordinates. The conditional function may be defined by the ratio of the two positive-kernel integrals, ensuring measurability.

## 3. Returning to true readings

Uniformly at good exteriors and fixed $N$,
$$
             \mathbb E_*|PZ-f^{(N)}|^2
                 \le C k_N\left(B^{-2/1000}+
                                      \frac{N^2}{m^2\kappa}\right)
                         +O_N(B^{-\infty}).                          \tag{2}
$$
Indeed [the posterior response identity (2)](WILSON_POSTERIOR_MEAN_RESPONSE.md#2-response-estimate) gives
$$
       \Delta^{1/2}(X-\mathbb E_*X)=
         (\Delta C_\kappa)^{1/2}T+(\kappa C_\kappa)^{1/2} Z+R_0(Z).
$$
Use the bounded covariance norms of $T,Z$ and the $O(B^{-2/1000})$ covariance norm of the centered $R_0$. On the selected modes $\Delta C_\kappa$ and $1-(\kappa C_\kappa)^{1/2}$ have norm at most $C N^2/(m^2\kappa)$. Replacing the mean by the true conditional mean and including the smooth cutoffs costs only the arbitrary-power error by the polynomial bounds and negligible failure probabilities. This proves (2).

By the Lipschitz bound, replacing $PZ$ by $f^{(N)}$ in $H_Y$ costs $o_N(1)$ in squared norm. Combining the preceding estimates, integrating over good exteriors and using $\kappa^{-1}=o(m^2/N^2)$ for fixed $N$ gives (1). Set $H_Y=0$ off the good set. Removing the restriction of the joint law costs $O(B^{-\infty})$ by boundedness and the conditional probability estimate. The same approximation holds for other fixed sup bounds by rescaling.

## 4. A fixed dictionary

For each $\eta>0$ and fixed upper bound on $\mathcal D_B(u)$, choose $N$ large enough in (1). Up to an additional $\eta$ in $L^2$ we can use a fixed finite sum of sines, cosines and a constant in place of $H_Y$, with bounded measurable coefficients depending on $Y$. The frequencies can be chosen rational. Here are details to keep the approximation uniform in the exterior.

The second moments of $f^{(N)}$ are bounded at fixed $N$, so outside a large fixed box the probability is arbitrarily small. Take a periodic cube with side $2\pi M_0$, $M_0$ a positive integer, enclosing that box strictly. Multiply $H_Y$ by a fixed Lipschitz cutoff equal to one on the smaller box, supported away from the periodic faces, and extend periodically. These functions have a common Lipschitz bound and sup norm at most one. Convolution with a product Fejér kernel gives trigonometric polynomials bounded by one and converging uniformly in $Y$. Indeed the kernels have mass one and their mass off any fixed neighborhood of zero tends to zero by the one-dimensional formula $|\sum_{j=0}^{p-1}e^{ijx}|^2/p$ with normalized angular measure. The coefficients are measurable and uniformly bounded by the integral formulas. Control the remaining tails by the two sup bounds. This proves the claim.

In particular for $S_t^B=\exp(-(m^2/b)t L_F)$ and $|g|\le1$ invariant at $I$, every fixed $t>0$ admits this approximation of $S_t^B g$ uniformly in $g$. Use the spectral inequality $\mathcal D_B(S_t^B g)\le(2e t)^{-1}$ and preservation of the bound and symmetry by conditional heat. This is a compactness assertion modulo the exterior. There is no compactness assertion about functions of $Y$ itself.

