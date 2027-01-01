# Conditional variance with an inverse-power error on growing Wilson boxes

27 December 2026 (New York) · Proof for review · [Observation convexity](WILSON_SMOOTHED_WILSON_CONVEXITY.md) · [Conditional spectral estimate](WILSON_CONDITIONAL_WILSON_MIXING.md)

## 1. Result

Take the homogeneous four-dimensional $SU(2)$ Wilson measure with coefficient $b$, density proportional to $\exp(-b\sum_p(1-\operatorname{Re}P))$ against product Haar. Use the real quaternion part and the unit three-sphere link metric. Write
$$
       B=\sqrt b\to\infty,\qquad B\le m\le B^{1+1/2000},
              \qquad \min\text{ period}>400m .
$$
Let $I$ be a specified cube of $m$ sites per coordinate on a lift of the torus. Take $F$ to be all links touching $I$, and hold all other links fixed in the conditional law. Denote conditional expectation given those exterior links by $\mathbb E_F$. Suppose $f$ is any real measurable reading of all links, smooth in the free factors, invariant under vertex gauge transformations at $I$ and bounded by one. Use counting norms on free link gradients. Then for every fixed $D>0$ and all sufficiently large $B$,
$$
   \boxed{\displaystyle
      \|f-\mathbb E_F f\|_{L^2}^2
          \le (1+C B^{-1/1000})\frac{m^2}{3\pi^2 b}\,
                    \mathbb E |\nabla_F f|^2+C_D B^{-D}.}             \tag{1}
$$
Expectations are over the entire Wilson law, including the actual exterior. Constants and thresholds are uniform in the reading and permitted volumes. For arbitrary bounded $f$ as above the additive error acquires the factor $\|f\|_\infty^2$. The estimate is a weak Poincaré bound with a uniform additive error. It gives no assertion of an exact $L^2$ spectral gap at fixed $b$.

## 2. Proof

We use [the relative section construction](WILSON_RELATIVE_COULOMB_GUIDE.md). In the notation of [the variance reduction (3)–(4)](WILSON_SMOOTHED_WILSON_DOMAIN.md#2-a-variance-reduction-with-its-exact-error-convention), let $f_Y$ denote the reading on the scaled section with the given exterior. On this section set
$$
          g_Y(z)=\mathbb E_{\mu_z} f_Y,\qquad
        e(z)=\mathbb E_{\mu_z}
                           \|\nabla_{\mathcal H} f_Y\|_{C_\kappa}^2,
           \qquad \|v\|_{C_\kappa}^2=\langle v,C_\kappa v\rangle .
$$
Here $\kappa=B^{-1/50}$, $\mathcal H=\ker d_0^*$ and $C_\kappa=(\Delta+\kappa)^{-1}$ on $\mathcal H$, with $\Delta$ the relative link Laplacian. The posterior Hessian bound of [the moment estimate §1](WILSON_PINNED_WILSON_MOMENTS.md#1-small-hessian-perturbation) gives, for $\alpha=1-O(B^{-9/10})$,
$$
    \operatorname{Var}_{\mu_z}(f_Y)\le \alpha^{-1} e(z),\qquad
       \operatorname{Var}_{\mu_z}\langle v,X\rangle
                             \le\alpha^{-1}\langle v,C_\kappa v\rangle .
$$
All these assertions are uniform for $z\in\mathcal Z_Y$, the convex set of observations. The reading on the section is smooth since the choice of boundary frames was made from the exterior alone and the map from scaled logs to representatives is smooth.

Differentiating the Gaussian conditional density on the fixed compact section gives
$$
      \langle v,\nabla_z g_Y\rangle
                       =\kappa\,\operatorname{Cov}_{\mu_z}
                                              (\langle v,X\rangle,f_Y).
$$
By the two bounds and Cauchy, $\|\nabla_z g_Y\|_{C_\kappa^{-1}}^2\le\kappa^2\alpha^{-2}e(z)$. Put $\lambda_m=12\sin^2(\pi/(2(m+1)))$. Since $\Delta\succeq\lambda_m$,
$$
  \|\nabla_z g_Y\|_{(\kappa\Delta C_\kappa)^{-1}}^2
                   \le \frac{\kappa}{\lambda_m}\alpha^{-2}e(z).
$$
By [the marginal variance estimate (2)](WILSON_SMOOTHED_WILSON_CONVEXITY.md#2-variance-for-the-auxiliary-marginal) and the variance reduction, the two conditional contributions at any successful exterior together are bounded by
$$
      (1+C B^{-1/1000})
             (1+\kappa/\lambda_m)\int_{\mathcal Z_Y} e(z)\,d\rho_Y(z).
$$
The posterior term and the smoothed term use the same unnormalized integration over $\mathcal Z_Y$. Now $\|C_\kappa\|_{\rm op}\le(\kappa+\lambda_m)^{-1}$, so the coefficient on the ordinary squared gradient is at most
$$
             (1+C B^{-1/1000})
                   \frac{1+\kappa/\lambda_m}{\kappa+\lambda_m}
                        =\frac{1+C B^{-1/1000}}{\lambda_m} .
$$
Weight by the conditional probability of the section and average over the exterior. The discarded probability errors are $O(B^{-\infty})$ by [the observation domain bound (2)](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain). The energy comparison (4) in that note supplies the factor $h^2=1/b$. Finally $\lambda_m^{-1}=m^2(1+O(m^{-1}))/(3\pi^2)$ by the elementary sine expansion. This proves (1).

## 3. Scope

The support restriction is on the **updated links**. The reading can depend arbitrarily on the exterior, including being selected with the exterior. Since both sides of (1) are averaged, no uniform inequality over adversarial boundary data is needed. The proof uses the homogeneous Wilson straight-path bound to enter a large convex section, and a density calculation on that section. It does not rely on the earlier integrated Bochner estimate. In particular the error applies directly to bounded functions even when their energy is below every inverse power.

The scale $m$ is still polynomial in the bare coefficient. Conditional relaxation on such boxes does not bound correlations at fixed nonzero physical distances along a continuum limit with exponentially decreasing mesh. The loss through the discarded set is also only an arbitrarily high power bound. No transfer-matrix or continuum mass bound follows here without a further comparison.

