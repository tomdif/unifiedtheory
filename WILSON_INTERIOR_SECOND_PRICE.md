# The second Wilson coefficient given the entire distant exterior

29 December 2026 · Proof for review · [Large-patch estimate](WILSON_LARGE_PATCH_TRANSPORT.md) · [Corrected force](WILSON_CORRECTED_FORCE.md) · [Square](WILSON_CORRECTED_FORCE_SQUARE.md) · [Consequences](WILSON_SECOND_PRICE_WINDOWS.md) · [Finite checks](scripts/wilson_interior_second_checks.py)

## 1. Result

Use the ordinary isotropic $SU(2)$ Wilson law on a four-dimensional periodic rectangle with probability Haar and weight proportional to $\exp(b\sum_q\operatorname{Re}U_q)$. The real part is half the defining trace. Put
$$
           X_f=b(1-\operatorname{Re}U_f)
$$
for one plaquette $f$. There is a universal finite constant $c_2$ such that for every fixed finite $p\ge1$, integer $1\le R\le b^{1/3}$, sufficiently large $b$ and all even periods at least $C_* R\log(2b)$,
$$
 \boxed{\displaystyle
      \left\|\mathbb E[X_f\mid\mathcal E]
                          -\left(\tfrac34+\frac{c_2}{b}\right)\right\|_p
                                          \le C_p R^{-4}.}          \tag{1}
$$
Here $\mathcal E$ may use **all links** at minimum vertex sup distance at least $C_1R$ from $f$, with sufficiently large fixed constants. The probability norm is in the actual periodic law. The estimate at $R=\lfloor b^{1/3}\rfloor$ gives error $O_p(b^{-4/3})$ after the second coefficient, even in this conditional expectation. In particular it gives the same error for the ordinary mean. Under the earlier [identification of the mean coefficient](WILSON_SECOND_PRICE_VALUE.md) we have $c_2=c/6$ in that notation. Existence of the constant and the stated accuracy below do not require that identification.

The range $R\le b^{1/4}$ follows from [the shorter estimate](WILSON_COMPACT_PLAQUETTE_PREDICTION.md), rounding down to a dyadic there and absorbing the bounded coefficient divided by $b$. We prove the extra range and the existence of the coefficient together. This local weak-coupling estimate leaves unresolved the behavior at distances exponentially large in $b$.

## 2. Expansion with a constant fixed by a finite patch

Write $B=\sqrt b$, $g=1/B$ as in [the transport argument](WILSON_LARGE_PATCH_TRANSPORT.md). Temporarily allow any fixed comparison constants in $c_0 B^{1/2}\le R\le C_0 B^{2/3}$. Use the centered open cube $P$ of side $L$ comparable to $R$ and the small Coulomb chart there. Choose the constants of the exterior separation and periods larger than all the required local margins. The patch radius, target location and orientation, and deterministic stencils are fixed choices once $R$ and the smaller radius $r\asymp B^{1/2}$ are fixed. For a given orientation choose the coordinate axes of the patch by permuting axes of a single canonical placement. All calculations are internal to this patch, with moment bounds in the original law.

The ingredients are the following.

* [A joint bound on several time steps](WILSON_LARGE_PATCH_TRANSPORT.md#2-accurate-averages-on-the-interior) and the error when changing frames give $O_p(R^{-2})$ for the terminal smoothed curvature. The derivative on the transported factor cancels to first order.
* [A correction linear in the potential](WILSON_CORRECTED_FORCE.md#1-target-and-construction) gives for each scaled curvature component an adjoint representation with residual $O_p(R^{-2})$ in all fixed moments. The correction is perpendicular to the leading direction at each link.
* [Squaring the approximation](WILSON_CORRECTED_FORCE_SQUARE.md) leaves the residual only at order $R^{-4}$. The remaining second coefficient is determined by [quadratic moments of the potential](WILSON_POTENTIAL_SECOND_MOMENTS.md), needed to accuracy $O_p(R^{-1})$. The product of this last error and $g^2$ is at most $C_p R^{-4}$.

Thus, for $F=B\operatorname{Im}U_f$ in the rooted chart and an orthonormal color basis $u_j$, we have
$$
       \mathbb E[|F|^2\mid\mathcal E]
          =\tfrac32+g^2\sum_{j=1}^3 k_{u_j}(P,R,r)+O_p(R^{-4}).      \tag{2}
$$
As the root is the face base, the same identity holds on removing all cutoffs, using the bounded raw size and negligible exceptions. We also need
$$
                         \mathbb E[X_f^2\mid\mathcal E]
                                   =15/16+O_p(g).                   \tag{3}
$$
For clarity use the smaller stencil (3) of [the transport calculation](WILSON_LARGE_PATCH_TRANSPORT.md#1-scales-and-chart). For $F_j=u_j\cdot F$, it gives $F_j=\delta V_j+O_p(g)$ with the single rotated row $\beta_{f,r}$. Its contraction with $D F_k$ equals $\delta_{jk}/2+O_p(g)$ by the local derivative and $(d\beta_{f,r})_f=1/2$. The latter is exact for sufficiently large $r$, since the cutoff Green function agrees with the infinite one on the needed neighbors. Holding the exterior fixed, insert this representation on the first factor in a product of two or four such coordinates. Integrate by parts on the rest and use Hölder and Jensen for the residual with higher moments. This gives the Gaussian pairings with variance $1/2$ up to $O_p(g)$. Therefore $\mathbb E[|F|^4\mid\mathcal E]=15/4+O_p(g)$. The exact identity $X_f=|F|^2/2+X_f^2/(2b)$ and [the uniform moments](WILSON_FACE_LAPLACE_ORDER.md#1-bound) prove (3).

Substitute (2)–(3) in the same exact identity. For a deterministic number $k(R,r)$ of bounded magnitude we obtain
$$
 \begin{split}
   \mathbb E[X_f\mid\mathcal E]&=\tfrac34+g^2 k(R,r)+O_p(R^{-4}),\\
   k(R,r)&=\tfrac12\sum_{j=1}^3 k_{u_j}(P,R,r)+15/32 .              \tag{4}
 \end{split}
$$
The error from (3) is $O_p(g^3)$, within the claimed remainder. The formula includes no parameter of the ambient torus or coupling once the patch and stencil choices are given.

## 3. Removing the stencil dependence

For any sufficiently large real $B$ use canonical choices $R_B=\lfloor B^{2/3}\rfloor$ and $r_B$ the largest dyadic below $\epsilon B^{1/2}$ for a fixed small $\epsilon>0$. Put $k_B=k(R_B,r_B)$. For $B\le B'\le2B$ use one ordinary even torus large enough for both choices. At coefficient $(B')^2$, both patches and both smaller radii are allowed in (4), with fixed scale comparability constants. Take expectations and subtract. It follows that
$$
                    |k_B-k_{B'}|\le C B^{-2/3}.
$$
The same comparison applies to orientations by canonical axis permutation, using an even cube for the two tests. Sum over successive doublings and a last ratio of at most two. This proves the existence of a single real $c_2$ with $|k_B-c_2|\le C' B^{-2/3}$.

For a smaller admissible $R$, compare its $k(R,r)$ in the same way, at the same $b$, to the canonical patch, using any auxiliary even cube large enough to accommodate both. This gives $|k(R,r)-k_B|\le C B^2 R^{-4}$. Since these are deterministic finite numbers independent of the ambient periods, use that bound in (4) on the original torus, which need only allow the smaller patch. This proves (1). Finally on even cubes with $n\ge b$, summing over the six orientations and taking expectations identifies $6c_2$ with the coefficient of [the periodic mean argument](WILSON_SECOND_PRICE_COEFFICIENT.md#1-statement) if using that result.

## 4. Verification boundary

The [finite tests](scripts/wilson_interior_second_checks.py) check Taylor coefficients on noncommuting words, the projection and curvature contractions on small matrices and the fixed-stencil comparison. [Lean deductions](UnifiedTheory/Audit/WilsonInteriorSecondBounds.lean) cover finite algebra and estimates. The path, conditioning, chart and uniform moment arguments are mathematical proofs for review. The formal files do not verify the full asymptotic theorem.
