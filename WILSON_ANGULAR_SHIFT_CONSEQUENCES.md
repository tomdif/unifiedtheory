# Translation, conditioning and prediction in the spatial angle list

27 December 2026 · Proof for review · [Fisher bound and scores](WILSON_DIRECTIONAL_ANGLE_FISHER.md)

## 1. Translations even with other variables revealed

Use the complete spatial angle list $r$ with scale $h=(1+b)^{-1/2}$ as in the score proof. Let $W$ have orthonormal columns in its real coefficient space. Set $Y=W^{\mathsf T}r$ and reveal $Z$ consisting of the spacetime exterior of the slice and all components of $r$ perpendicular to the columns. Write $p_Z$ for the conditional density of $Y$. Then
$$
         4\mathbb E\int|\partial_v\sqrt{p_Z}|^2\le C |v|^2
$$
for every deterministic direction. Indeed in [the score identity (4)](WILSON_DIRECTIONAL_ANGLE_FISHER.md#2-divergences-in-the-gibbs-measure) for $Wv$, multiply the test by any smooth function of the perpendicular coordinates. Its derivative in this direction is zero. Disintegrate the identity and apply the same argument for the square root. Existence of the conditional densities follows from absolute continuity in orthogonal coordinates. Any smaller information in $Z$ is also allowed.

With the Hellinger convention $H^2(p,q)=\int(\sqrt p-\sqrt q)^2$ and TV the supremum over events,
$$
    \mathbb E\,\operatorname{TV}^2(p_Z,p_Z(\cdot-v))
         \le\mathbb E\,H^2(p_Z,p_Z(\cdot-v))\le C|v|^2/4 .            \tag{1}
$$
Use Cauchy on the product of the sum and difference of the square roots, then the Sobolev translation bound from integrating the derivative along the segment, first for smooth approximants. This also controls the observable change under independent random shifts with the squared displacement averaged on the right.

For a single unit column, any interval of length $\delta$ with location allowed to depend on $Z$ has average conditional probability at most $C'\delta$. Indeed an absolutely continuous version of $p_Z$ on the line satisfies
$$
             \sup p_Z\le \int|p_Z'|
                       \le2\left(\int|(\sqrt{p_Z})'|^2\right)^{1/2}
$$
and Jensen gives the result. Hence the expected squared error of any prediction of that coordinate from $Z$ is at least a fixed positive constant. Another proof uses the score directly as follows.

## 2. A gradient test with no degree cutoff

For smooth $\phi$ of $Y$, with deterministic parameters, one has
$$
   \boxed{\displaystyle
       |\mathbb E\nabla\phi(Y)|^2\le
                   C\,\mathbb E\operatorname{Var}(\phi(Y)\mid Z).}       \tag{2}
$$
Indeed the score $\xi(Wv)$ of the preceding proof has conditional mean zero given $Z$, by the same perpendicular test. The derivative pairing equals $\mathbb E[\xi(Wv)(\phi-\mathbb E[\phi\mid Z])]$. Take the supremum over unit $v$ in Cauchy's inequality. In particular
$$
          \mathbb E\operatorname{Cov}(Y\mid Z)\succeq C^{-1}I .          \tag{3}
$$
Use $\phi(y)=v^{\mathsf T}y$. At a fixed lattice the variables range over a compact set so the linear test is legitimate. Equation (2) controls the **mean derivative**, with no estimate of the full squared gradient of an arbitrary function. The conditioning in (3) concerns angles perpendicular to this fixed projection and the exterior, with no other data on the original cut.

## 3. Frequency and spectral consequences

For all nonzero real vectors $v$,
$$
        \mathbb E\left|\mathbb E[e^{i v\cdot Y}\mid Z]\right|^2
                                    \le \min(1,C/|v|^2) .             \tag{4}
$$
Test the conditional identity with the exponential and unit direction $v/|v|$. The modulus of the exponential is one, giving (4) by conditional Cauchy. Thus high frequencies in the normalized angular variables are hard to predict even given $Z$.

Use stationary time and the physical one-tick transfer $P$ and spectral projection $E_\lambda$ of [the slice spectrum](WILSON_SLICE_GRADIENT_SPECTRUM.md). For $g=e^{i v\cdot Y}$ (not centered), taking the preceding slice among the observations gives
$$
          \|E_\lambda g\|^2\le e^{2\lambda}\|Pg\|^2
                            \le C e^{2\lambda}|v|^{-2} .             \tag{5}
$$
The same estimate holds if we multiply this exponential by an arbitrary function of the perpendicular angle list bounded in modulus by one, since it factors out in (4). For any such choices with $|v|\to\infty$, (5) gives vanishing absolute weight in every bounded physical energy window, including the vacuum. If the $L^2$ norms of the multipliers are bounded below, the fraction vanishes as well. With unit modulus the norm is one.

This uniform estimate concerns one frequency or a bounded sum in absolute coefficient norm of frequencies tending to infinity. A superposition with many coefficients can require a different estimate. In particular (5) makes no exclusion of states reading collective slowly varying functions of the complete angle list.
