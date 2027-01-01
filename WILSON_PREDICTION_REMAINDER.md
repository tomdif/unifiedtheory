# A positive remainder for the full plaquette covariance

29 December 2026 · Proof for review · [Overview](WILSON_NEUTRAL_PAIR_WINDOW.md) · [Bulk rates](WILSON_BULK_NEUTRAL_RATES.md) · [Pressure on intervals](WILSON_SECOND_PRICE_WINDOWS.md)

## 1. A finite-range part and a prediction

Use $X_f=b(1-\operatorname{Re}U_f)$ under the isotropic four-dimensional $SU(2)$ Wilson law, $S=\lfloor b^{1/3}\rfloor$, $g=b^{-1/2}$. Take either an even periodic rectangle of periods at least $C_* S\log(2b)$, or any periodic Gibbs state on the whole lattice by [the bulk argument](WILSON_BULK_MIDPOINT.md#4-inputs-for-the-local-estimates). Write
$$
                 G_{fh}=\tfrac32\Pi_{fh}^2
$$
on the infinite lattice, with $\Pi$ the curl projection. On a torus use the periodization $G_{\rm per}$ of this **squared kernel**, summing over all lifts of the displacement. We denote either by $G_*$ below. It is absolutely summable by the projection identity.

Predict $X_f$ by $Y_f$ using all links outside the cube centered at the geometric center of $f$ of sup radius $C_1 S$, with $C_1$ sufficiently large. For definiteness the removed links have midpoint at distance less than $C_1S$. This convention respects every lattice isometry of the law. Let $C_X,C_Y$ denote centered covariances. There is a translation-invariant matrix kernel $D$ with
$$
 \boxed{\begin{aligned}
       C_X&=D+C_Y,\qquad C_Y\succeq0,\qquad
                                 |(C_Y)_{fh}|\le C S^{-8},\\
       D_{fh}&=0\quad\text{at distance greater than }C_2 S,\\
        |D_{fh}|&\le C(1+\operatorname{dist}(f,h))^{-8},\\
       \sup_f\sum_h |D_{fh}-(G_*)_{fh}|&\le Cg .
 \end{aligned}}                                                      \tag{1}
$$
In particular there is a simultaneous comparison for arbitrary finite complex face weights $w$,
$$
   \left|\operatorname{Var}\Big(\sum_f w_f X_f\Big)
      -\operatorname{Var}\Big(\sum_f w_f Y_f\Big)
                       -w^*G_* w\right|\le C g \|w\|_2^2 .           \tag{2}
$$
All moments and exterior comparisons here are uniform in the indicated volumes or states.

Indeed the [interior expansion](WILSON_INTERIOR_SECOND_PRICE.md#1-result) gives $\|Y_f-\mathbb E Y_f\|_2\le C S^{-4}$. For disjoint removed regions with no common interacting plaquette, condition on the complement of their union. The two predictions are measurable there by the specification, and conditional independence identifies the covariance with $C_Y$ as in [the decomposition (5)](WILSON_SECOND_PRICE_WINDOWS.md#2-an-operator-decomposition-valid-at-the-prescribed-coefficient). This proves the support and prediction bounds. For $d=1+\operatorname{dist}(f,h)\le S/10$ we have
$$
                  |(C_X)_{fh}-G_{fh}|\le C g d^{-13/2}             \tag{3}
$$
using a nearest lift, by [the product comparison (1) and (4)](WILSON_NEUTRAL_WINDOW_PRODUCTS.md). The distance may use the bases or geometric centers, adjusting constants and the threshold for bounded shifts. Here $G_{fh}=O(d^{-8})$ and $g d^{3/2}\le C$. From $S/10$ through $C_2S$ use the same two-region prediction argument with radius a sufficiently small fixed fraction of $S$. This gives $O(S^{-8})$ there. These estimates prove the pointwise assertion on $D$. The row-sum error through $S/10$ in (3) costs $O(g)$ by summability. Subtracting the predicted entries through $C_2 S$ costs $O(S^{-4})$. The intermediate range and the tail of $G$, including all extra periodized terms, cost $O(S^{-4})$ as well. This proves (1) and (2).

## 2. Pressure response

Since the row sum of $G_*$ is $3/4$ by $\Pi^2=\Pi$ and $\Pi_{ff}=1/2$, (2) with constant weights in finite volume gives
$$
                 b^2 f_V''(b)\ge 9/2-C b^{-1/2}.                  \tag{4}
$$
Here $f_V$ is log partition per site with exponent minus $b$ times the total unscaled price. Take the thermodynamic limit against nonnegative smooth tests to obtain the corresponding measure inequality for $f''$. With $a=9/2$, for any interval $J\subset[b/2,2b]$ this gives
$$
                \|t^2\,df'(t)-a\,dt\|_{\rm TV(J)}
                         \le C(b^{-1/2}|J|+b^{-1/3}).               \tag{5}
$$
Indeed the negative variation is bounded by (4), and the signed mass is bounded by [the second coefficient integration (2)](WILSON_SECOND_PRICE_WINDOWS.md#1-uniform-second-coefficient-and-pressure), with the $O(|J|/b)$ term included. The same assertion holds for finite even tori with the uniform margins throughout the interval. The scalar pressure allows an exceptional response on very short intervals. No upper bound on $f''$ at a prescribed coefficient is used here.

## 3. Why the sign matters

In the bulk, the matrix spectral measure of $C_X$ minus $\widehat D\,dp$ is the **positive** measure of the predictions. Here $dp$ denotes probability Haar measure on the four-torus. Since $D$ has bounded absolute row sum and bounded second spatial moment by (1), its transform has uniformly bounded derivatives through order two. Its sixth derivatives are bounded by $CS^2$, by summing $d^{6-8}$ to the support radius in four dimensions. This permits [one-sided interpolation in the clock angle](WILSON_CLOCK_INTERPOLATION.md) for the difference between the full density and $\widehat D$. Treating just the $O(g)$ discrepancy from $G$ as a uniform error in that interpolation would be too costly at very small angles.

