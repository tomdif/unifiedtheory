# A Wilson Bochner lower bound beyond fixed multiples of $\sqrt b$

27 December 2026 (New York) · Proof for review · [Spatial estimate](WILSON_SPATIAL_CORRECTED_ENERGY.md) · [Proof guide](WILSON_POLYNOMIAL_SUPPORT_GUIDE.md)

## 1. Statement

Use the full four-dimensional $SU(2)$ Wilson law at coefficient $b$, $B=\sqrt b\to\infty$. Suppose every period is greater than $400m$ and
$$
                          B\le m\le B^{6/5}/3 .
$$
Take smooth equivariant horizontal link fields on the product of unit three-spheres, supported for every sample on the internal links of a cube of $m$ sites per side. Use ordinary counting norms. Denote $V=\|f\|^2$ and assume
$$
          0<\mathbb E V,\qquad
               \|V/\mathbb E V\|_{L^p}\le C b^D
$$
for any fixed $p>1$, $C,D<\infty$. With the notation of [the integrated form](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization), define
$$
    \mathcal R_b(f)=
       \frac{\mathbb E[\|\nabla^{\rm conf}f\|_{\rm HS}^2
                     +2\|f\|^2+b\,\operatorname{Hess}S_4(f,f)]}{\mathbb E V}.
$$
For $f=\nabla F$ with $F$ a gauge-invariant reading of those links this is precisely $\mathbb E|\mathscr L F|^2/\mathbb E|\nabla F|^2$ for the configuration generator in that note. Then for sufficiently large $B$
$$
     \boxed{\displaystyle
            \mathcal R_b(f)\ge\frac{4\pi^2 b}{m^2}
                                            -C' B^{-1/4000000}.}     \tag{1}
$$
The constants and thresholds may depend on the polynomial moment parameters. For example for any sequence satisfying these conditions with
$$
                             m\le B^{1+1/10000000}
$$
the ratio obeys $\liminf (m^2/b)\mathcal R_b(f)\ge4\pi^2$. More generally this follows for $m=o(B^{1+1/8000000})$ in the indicated range. The powers are conservative. They provide a growing interval of scales, with no useful numerical threshold asserted.

## 2. Proof

Use the [normalized conventions](WILSON_QUANTITATIVE_SPIN_CONTROL.md#4-uniform-averaging-of-the-errors) by constant rescaling of $f$. The quotient is unchanged and equals $\mathcal B_b(f)$ in those conventions. If it exceeds 100 the result is immediate since $b/m^2\le1$. Otherwise [the corrected spatial estimate (1)–(2)](WILSON_SPATIAL_CORRECTED_ENERGY.md#1-a-spatially-corrected-list) gives
$$
  \mathcal R_b(f)\ge
     \mathbb E[{\bf1}_{\mathscr G} b\|\delta f^\sharp\|^2]-C n^{-1/2},
 \qquad \mathbb E[{\bf1}_{\mathscr G}\|f^\sharp\|^2]
                                  \ge 1-C h n^3 A-O(B^{-1}),
$$
where $h=B^{-1}$, $A=B^{10^{-9}}$, $s=\lfloor B^{1/100}\rfloor$, $n=\lfloor s^{1/20000}\rfloor$. The second estimate uses the norm comparison in that result and the negligible expected norm outside $\mathscr G$. At each regular sample $f^\sharp$ is supported on a lifted cube of side $M\le m+C n$ with zero exterior. The product Dirichlet sine basis gives
$$
              b\|\delta f^\sharp\|^2
                      \ge 16 b\sin^2\left(\frac{\pi}{2(M+1)}\right)
                                                        \|f^\sharp\|^2 .
$$
Use the larger cube if necessary. The coefficient is at least $(4\pi^2 b/m^2)(1-C(n+1)/m)$ for large $B$, by the elementary cubic remainder of sine. The errors from the finite support extension and changing the norm are $O(n^{-1})$. Since $n^{-1/2}=O(B^{-1/4000000})$, (1) follows. Multiplication by $m^2/b$ gives the stated consequences.

## 3. Spectral interpretation

If a sequence of gauge-invariant readings has generator spectral measure supported in $[0,\lambda_b]$ and meets the support and moment hypotheses, its energy-weighted mean is at most $\lambda_b$. It must therefore have $\lambda_b$ at least the right side of (1). The same lower bound applies to readings for which the mean itself is used as the dynamical scale. The support requirement concerns **all four coordinates**, and is a requirement on the gradient at the sample.

Taking a sharp spectral cutoff of an arbitrary locally supported reading does not generally preserve that spatial support. Likewise the moment assumption is relative to the energy and need not hold for arbitrary sequences. Thus (1) cannot be used as a uniform Poincaré inequality for the full Wilson measure by localizing an unknown eigenfunction without additional estimates. The increase in the exponent of $B$ is small and still far from physical distances which can grow exponentially in $b$.
