# Conditional replacement of the plaquette energy by a smoothed square

29 December 2026 · Proof for review · [Separated products](WILSON_NEUTRAL_WINDOW_PRODUCTS.md) · [Earlier scalar expansion](WILSON_INTERIOR_SECOND_PRICE.md) · [The square identity](WILSON_CORRECTED_FORCE_SQUARE.md)

## 1. A centered estimate

Use the isotropic periodic Wilson law on $SU(2)$ with $B=\sqrt b$, $g=B^{-1}$, $S=\lfloor B^{2/3}\rfloor$, even periods at least $C_* S\log(2b)$. For $r$ a sufficiently large integer through $S$, center a patch of side a large fixed multiple of $r$ at the target face $f$. Root its small Coulomb chart at the base of $f$. Let $F_i=B\operatorname{Im}U_i$ in that frame and write
$$
    X_f=b(1-\operatorname{Re}U_f),\qquad
    T_f=\sum_i\phi_r(i-f)F_i,\qquad
    L_f=\tfrac12 |T_f|^2,\qquad
    \phi_r=\delta_0-\Delta G_r,                                    \tag{1}
$$
using only the orientation of $f$ in the sum. Here $G_r$ is the compact scalar Green kernel of [the force proof](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error). It agrees with the infinite kernel within radius $r$ and vanishes beyond $2r$. Use smooth chart cutoffs on the smoothed readings supported within this patch. Put $A^\circ=A-\mathbb E A$.

For any information $\mathcal E$ from links outside the patch with an extra layer of separation,
$$
  \boxed{\displaystyle
   \|\mathbb E[X_f^\circ-L_f^\circ\mid\mathcal E]\|_p
            \le C_p(g/r^3+g^2/r)
            \le C'_p r^{-4}g r^{3/2}.}                             \tag{2}
$$
Also $\|T_f\|_p\le C_p r^{-2}$, so both $\|L_f\|_p$ and $\|\mathbb E[X_f^\circ\mid\mathcal E]\|_p$ are at most $C_p r^{-4}$. These are bounds for fixed $p<\infty$ in the actual periodic law. In particular the error in (2) relative to $r^{-4}$ tends to zero if $r=o(S)$. The centering lets the complete deterministic part of a finite-stencil calculation drop out.

## 2. Estimates with the smaller stencil

Take a dyadic $s\asymp\min(r,\sqrt B)$ small enough for the interior margins. For $r\le\sqrt B$ the compact force and averaged curvature estimates of [§§1 and 3 here](WILSON_COULOMB_FORCE_SQUARE.md) apply at a sufficiently small fixed dyadic fraction of $r$ in the same chart. The weight $\phi_r$ is bounded by $Cr^{-4}$ and supported on an $O(r)$ box. For $r\ge\sqrt B$ use [the large patch estimate](WILSON_LARGE_PATCH_TRANSPORT.md#2-accurate-averages-on-the-interior). This proves the stated bound on $T_f$ and gives at every needed interior face the short estimate
$$
               F_i=\delta(\beta_{i,s}r_{\cdot})+O_p(g+r^{-2}).     \tag{3}
$$
Here $\beta_{i,s}=d^*G_s(\cdot-i)$, with the orientation of $i$. In the vector adjoint notation $r_e$ is the frame rotation and component $u$ uses link velocity $\beta_{i,s}(e)r_e^{-1}u$ under $\delta=(g\nabla)^*$, with cutoffs. This notation distinguishes $r_e$ from the radius $r$.

Two changes to the range of the earlier interior proof will be needed. We give the estimates explicitly.

* The [potential second moment comparison (1)](WILSON_POTENTIAL_SECOND_MOMENTS.md#1-the-local-coefficients-to-be-used) holds with error $O_p(1/r)$ and the same prescription for the deterministic coefficients using the chosen $s$. Indeed the steps through (3) there give $O_p(r^{-1/2}+gr)$ for the smooth average of the potential. They use the upper size bound only. In the compact potential formula the extra errors from replacing the curl by $F$ and then using (3) here cost $O_p(r(g+r^{-2}))$. Together these are $O_p(r^{-1/2})$ since $gr^{3/2}\le1$. The residual is squared, and the error $g\log(2r)$ of the deterministic kernel calculation is at most $C/r$. The patch and the scaled potential bounds for smaller sides are as in [the comparison of frames](WILSON_CURVATURE_FRAME_COMPARISON.md#1-statement).
* For the raw target at the root,
$$
               \mathbb E[X_f^2\mid\mathcal E]=15/16+O_p(g+r^{-2}).
                                                                        \tag{4}
$$
Indeed (3) contracts with a raw derivative on another component at the same face to give the color inner product times $1/2$ plus $O_p(g)$, since $(d\beta_{f,s})_f=1/2$ exactly for $s$ large enough. Use (3) once in a second moment and once on a factor of a fourth moment as in [the earlier scalar proof (3)](WILSON_INTERIOR_SECOND_PRICE.md#2-expansion-with-a-constant-fixed-by-a-finite-patch). Uniform face moments bound all products with errors. The exact identity $X_f=|F_f|^2/2+g^2X_f^2/2$ at the root gives (4).

## 3. Keep the terminal square

For each color axis $u$ let $Y=\psi\,u\cdot F_f$ with the chart cutoff $\psi$. Use the [perpendicular correction (3)](WILSON_CORRECTED_FORCE.md#1-target-and-construction) with leading stencil at $r$ and correcting stencils at $s$. Its vector $V$ obeys the more explicit identity
$$
             Y-\delta V=u\cdot T_f+O_p(g^2r+g/r).                 \tag{5}
$$
In fact the initial local Taylor expansion has error $O_p(g^2r)$. In the quadratic correction the sum of absolute coefficients is $O(r)$ before the factor $g$. The error from use of (3) therefore costs $O_p(gr(g+r^{-2}))$. Moving the linear potential inside the adjoint has zero leading derivative by the cross product. Its remaining cost is $O_p(g^2r)$ by (4) in that construction. These estimates do not absorb the terminal smoothing into the residual bound.

The conditional square formula before any terms are discarded is
$$
 \mathbb E[Y^2\mid\mathcal E]=
 \mathbb E\!\left[
      2D Y(V)-\nabla^2\mathcal S(V,V)
       -g^2\big(2|V|^2+\operatorname{Tr}[(\nabla V)^2]\big)
       +(Y-\delta V)^2\ \bigm|\ \mathcal E\right],                  \tag{6}
$$
where $\mathcal S$ is the sum of unscaled prices. See [the adjoint argument](WILSON_COMPACT_PLAQUETTE_PREDICTION.md#2-squaring-a-local-adjoint). In the first three terms use [the frozen-frame and derivative expansions (3)–(7)](WILSON_CORRECTED_FORCE_SQUARE.md#2-frozen-frame-expansion). The estimates there use the uniform link moments, the upper bound on size and $s\le C r$ in the coefficient bounds. The local Taylor remainders cost $O_p(g^3\log(2r))$. The surviving quadratic polynomial in the potential has sum of absolute coefficients bounded independently of $s,r$, and carries the factor $g^2$. Thus by §2 the conditional expectation of these first three terms is a deterministic number with error $O_p(g^3\log(2r)+g^2/r)$. In particular retain the full deterministic term $2(d\beta_{f,r})_f-\|d\beta_{f,r}\|^2$. Discarding its difference from $1/2$ here could lose the desired accuracy.

By (5), $\|T_f\|_p\le C_p r^{-2}$ and Hölder, replacing the last square by $(u\cdot T_f)^2$ costs at most
$$
  C_p\left[r^{-2}(g^2r+g/r)+(g^2r+g/r)^2\right]
                                     \le C'_p(g^2/r+g/r^3).
$$
Here $g^2r^3\le 1$. Sum (6) over the three axes with factor $1/2$, restore the $g^2 X_f^2/2$ by (4), and remove the target cutoffs with negligible error. The resulting conditional expectation of $X_f-L_f$ is a deterministic number plus $O_p(g^2/r+g/r^3)$. Taking ordinary expectation and subtracting proves (2). The deterministic number can vary with the stencils and the coupling throughout this argument.

