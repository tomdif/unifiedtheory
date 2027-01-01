# Separated Wilson energies through the larger distance window

29 December 2026 · Proof for review · [Overview](WILSON_THREE_EIGHTHS_WINDOW.md) · [Conditional replacement](WILSON_WIDE_CONDITIONAL_PRICE.md) · [Joint comparison](WILSON_WIDE_WINDOW_WARD.md)

## 1. Estimate

Let $B=\sqrt b$ and $S=\lfloor B^{3/4}\rfloor$. Take the ordinary isotropic $SU(2)$ Wilson theory on an even periodic rectangle with periods at least $C_* S\log(2b)$ or in a periodic Gibbs state on the whole lattice. For fixed $k\ge2$ consider faces $f_1,\ldots,f_k$ of arbitrary orientations with bases in a box of diameter at most $S/8$. Set
$$
        m=1+\min_{i\ne j}|x(f_i)-x(f_j)|_\infty,\qquad
                     \epsilon_B(m)=B^{-1/8}+(m/S)^2 .
$$
Write $X_f=b(1-\operatorname{Re}U_f)$, $A^\circ=A-\mathbb E A$, $\Pi=d\Delta^{-1}d^*$ on the infinite lattice, and $Q_f=\tfrac12\sum_{a=1}^3 (Z_f^a)^2$ with three independent centered Gaussian lists of covariance $\Pi$ on the lifted box. For fixed finite $p$ we claim
$$
   \boxed{\displaystyle
    \left\|\mathbb E\!\left[\prod_j X_{f_j}^\circ\mid\mathcal E\right]
                       -\mathbb E\prod_j Q_{f_j}^\circ\right\|_p
                       \le C_{p,k} m^{-4k}\epsilon_B(m).}           \tag{1}
$$
The information $\mathcal E$ can use any links outside a sufficiently enlarged fixed multiple of the side-$S$ box. For two faces at distance $m-1$ this gives
$$
                 \operatorname{Cov}(X_f,X_h)=\tfrac32\Pi_{fh}^2
                                  +O(m^{-8}\epsilon_B(m)).         \tag{2}
$$
On the smaller window of [the earlier comparison](WILSON_NEUTRAL_PAIR_WINDOW.md#1-what-is-obtained) its error $O(g m^{-13/2})$ with $g=B^{-1}$ is still available. The two bounds can be minimized in their overlap.

## 2. Separated conditioning

First handle the periodic rectangle. For bounded $m$ use the [averaged velocity estimate (1)](WILSON_WIDE_WINDOW_WARD.md#1-the-estimate) at scale one in a common section and the exact single-face identity with $O_p(g^2)$ correction. This includes coincidences. For $m$ larger than a sufficiently large fixed constant, use local stencil radii $r=\lfloor c m\rfloor$ for a sufficiently small fixed $c$. Choose disjoint local sections and collars as in [the separated conditioning argument](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#2-separate-the-patches-first). The larger working section for the comparison of the separate readings is of order $S$ and contains all the stencils of [the joint estimate](WILSON_WIDE_WINDOW_WARD.md#1-the-estimate).

For each small cube use [the centered conditional estimate (2)](WILSON_WIDE_CONDITIONAL_PRICE.md#1-result) with $\mathcal B$ the information exterior to the union of the interiors. For $r\ge\sqrt B$ the difference between the conditional means of the centered price and centered half-square of the terminal row has norm at most $C_p r^{-4}(r/S)^2$. Below $\sqrt B$ use [the shorter estimate (2)](WILSON_NEUTRAL_REPLACEMENT.md#1-a-centered-estimate), with relative error at most $C(gr+g^2r^3)\le C' B^{-1/2}$. Both conditional means have size $O_p(r^{-4})$. The larger-cube estimates used in proving a local error concern its probability norm. The actual square to be substituted uses only the local section and stencil.

Each plaquette in the density involves at most one of the separated interiors, so the conditional laws factorize and depend on just their own collars. Telescope the product of the conditional means, use Hölder and condition again on $\mathcal E\subset\mathcal B$. Thus the replacement by the product of centered local half-squares in the desired conditional expectation costs $O_p(m^{-4k}\epsilon_B(m))$.

## 3. Moving to the large section

Compare each local terminal row to the corresponding row on the same faces in the common section, aligning the roots at the given face just for this comparison. For $r\ge\sqrt B$ use [the change of frame (2)](WILSON_WIDE_PATCH_CURVATURE.md#1-estimate-and-frame-comparison) on $r^2 T_{f,r}$, at cost $O_p((r/S)^2+B^{-1/8})$. The squared norm is independent of rerooting. For $r<\sqrt B$ we give the details since the diameter of the whole list can still be as large as $S/8$.

At these smaller radii use a short force row of length $s\asymp r$ in the **common** section. It gives the approximation with residual $O_p(g+r^{-2})$ as in [the small-radius argument (3)](WILSON_CURVATURE_FRAME_COMPARISON.md#3-the-summed-error). Its proof with a larger ambient side $S$ uses $g s\log^2(2S)=O(1)$, the local sums and the unaltered subscale cutoff of the Green row. For bounded $r$ one can also use only the bounded moments. The two frame rotations at a vertex differ by $O_p(B^{-1/2})$ by the large segment estimate for the common section and the same or a smaller bound for the small section. For the latter the absolute chord bound $O_p(g r)$ already suffices below $\sqrt B$. The derivative comparison uses the same two endpoint formula (2) of [the path calculation](WILSON_QUIET_PATHS.md#2-derivatives-in-a-frame). The log and derivative estimates on the smaller cubes follow from [the smaller-section proof](WILSON_CURVATURE_FRAME_COMPARISON.md#1-statement), also when the ratio of cube sides is large.

Repeat the moment argument in [the change of frame](WILSON_WIDE_PATCH_CURVATURE.md#1-estimate-and-frame-comparison). The first-factor residual before scaling now costs $O_p(B^{-1/2}(g+r^{-2}))$, and the same-factor derivative still costs $O_p(B^{-3/2})$. The partner bound uses $s\le C\sqrt B$ in the short coefficient sum, and $g S\le B^{-1/4}$ in the derivative sum. Its square root costs $O_p(B^{-1/8}r^{-2})$. After multiplication by $r^2$ all these are $O_p(B^{-1/8})$. This argument uses a short interior row in the common section, with the smaller section needed only for the frame rotation.

The scaled rows have bounded moments in both frames by the joint estimate and the local square estimate. Therefore the scaled squares and their ordinary centers change by $O_p(\epsilon_B(m))$. Telescope their product using Hölder, now without any conditional independence requirement. Finally apply [the joint Gaussian estimate (1)](WILSON_WIDE_WINDOW_WARD.md#1-the-estimate) to the common-section rows, with scale $r$, also with trivial exterior to compare the ordinary centers. The error $g r\log(2r)$ is $O(B^{-1/8})$. This proves the desired approximation by a product of centered Gaussian terminal half-squares.

For separated supports their cross pairings are exactly the original face pairings. Indeed $\Pi(e_f-\phi_r(\cdot-f))=d\beta_{f,r}$ on the source orientation, supported within $2r+O(1)$ of $f$. Use self-adjointness to replace each row in a cross pairing. The within-square pairs cancel against centering, as detailed in [the unsmoothing calculation](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#3-remove-the-smoothing-exactly-in-the-gaussian-expression). This proves (1)–(2).

## 4. The whole lattice and the limit

For every periodic Gibbs state on the whole lattice, [the midpoint argument in §4](WILSON_BULK_MIDPOINT.md#4-inputs-for-the-local-estimates) gives the simultaneous successive-step moment bound, the single-step conditional bound and the single-face exponential moments required in the chart and path calculations. All remaining estimates are on open patches, with adjoints justified by the Wilson specification. The stencil comparisons of deterministic coefficients can still use auxiliary periodic rectangles. Conditional factorization across separated interiors holds by the same specification. This proves the same assertions, with the same orders of errors.

It follows by [the Fourier limit of the curl projection](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points) that for **every** $1\ll n\ll b^{3/8}$ the rescaled centered energies at distinct points have the stated Gaussian half-square cross pairings. The error factor for fixed noncolliding configurations tends to zero since $B^{-1/8}\to0$ and $n/S\to0$. No distributional assertion at coincident points follows from this calculation.

