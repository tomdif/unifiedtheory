# Wilson action derivatives and separated energy insertions through side $b^{3/8}$

29 December 2026 · Proof for review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Prior scale](WILSON_INTERIOR_SECOND_PRICE.md)

## 1. Main estimates

Use the four-dimensional isotropic $SU(2)$ Wilson probability with plaquette term $b(1-\operatorname{Re}U_f)$, where the real part of the unit quaternion is the half trace. Put
$$
      X_f=b(1-\operatorname{Re}U_f),\qquad
      B=\sqrt b,\quad g=1/B,\qquad S=\lfloor B^{3/4}\rfloor .
$$
Work on the infinite lattice in a periodic Gibbs state or on an even periodic rectangle with shortest period at least $C_* S\log(2b)$ for a sufficiently large fixed constant. The estimates are for large $b$. Norms below are for each fixed $p<\infty$, $p\ge1$, in the original probability law, including when applied to a conditional mean. All orders of products are fixed.

* [Prediction](WILSON_WIDE_CONDITIONAL_PRICE.md). Information $\mathcal E$ supported beyond distance $C_1 R$ from $f$ for $1\le R\le S$ gives
$$
     \left\|\mathbb E[X_f\mid\mathcal E]-\tfrac34-c_2/b\right\|_p
                                           \le C_p R^{-4}.
$$
Here $c_2$ is the same second coefficient as in the [smaller-scale calculation](WILSON_INTERIOR_SECOND_PRICE.md). The error at $S$ is $O(b^{-3/2})$.
* [Separated products](WILSON_EXTENDED_PRICE_WINDOW.md). Write $\Pi=d\Delta^{-1}d^*$ for the infinite-lattice curl projection. At separation $m-1\le S/8$ we have
$$
    \left|\operatorname{Cov}(X_f,X_h)-\tfrac32\Pi_{fh}^2\right|
                    \le C m^{-8}\left(B^{-1/8}+(m/S)^2\right).
$$
For any fixed $k$ the statement there gives the conditional product of centered costs, with the Gaussian half-squares, exponent $-4k$ and $m$ the shortest separation plus one.
* [Pressure and distances beyond the window](WILSON_WIDE_CROSSING.md). The pressure derivative error through order $b^{-2}$ is $O(b^{-5/2})$. In infinite volume there is a common invariant component $0\le a_b\le C b^{-3}$ and
$$
   |\operatorname{Cov}(X_f,X_h)-a_b|\le C(m^{-8}+b^{-9/4} m^{-2})
$$
at all distances. Orientation differences of cell averages have the bound $C(m^{-8}+b^{-3/2}m^{-4})$.
* [Positive spectrum](WILSON_CUBE_ROOT_LIMIT.md). On the infinite lattice the symmetric scalar has the full limiting mass measure $3m^5\,dm/(512\pi^5)$ in the convention $d^3p/E$ at every distance scale $1\ll D\ll S$, including the earlier endpoint $D\asymp b^{1/3}$. Here $m$ denotes mass. This gives a channel upper bound $O(b^{-3/8})$ on the lattice energy infimum. The lower edge in physical units remains open.

## 2. Structure of the proof

The difficulty in extending the earlier distance scale is that $g^2 R$ exceeds $R^{-2}$ for $R\gg B^{2/3}$. Just estimating the terms of the force by absolute values loses the desired scale. Here is the order of the arguments.

1. [Open rows](WILSON_CHART_ROWS.md) use a surrounding cube for short compact force insertions and the open transverse projection for the smaller cube. This gives control of linear tests of the potential including boundary links. [Segments](WILSON_QUIET_PATHS.md) use it to bound parallel products in the section. The attenuation of auxiliary Gaussian noise can be computed exactly and compensated in advance.
2. [Curvature averages](WILSON_WIDE_PATCH_CURVATURE.md) compare those transports with untransported sums. The same-factor derivative vanishes to leading order by $[u,u]=0$. The [potential calculation](WILSON_WIDE_PATCH_POTENTIAL.md) handles the local quadratic term up to the walls and estimates the conditional first three moments of interior links.
3. [Odd terms](WILSON_ODD_FORCE_ROWS.md) control both the local cubic and a double sum with an inner cross product. The [force identity](WILSON_SECOND_FORCE_TAIL.md) uses them to keep the residual after the terminal average bounded by $C_p B^{-3/2}$. Its derivative formula in §2 is a chart calculation independent of the potential moments. [Squaring](WILSON_WIDE_FORCE_SQUARE.md) treats the linear terms near the wall and the interior cubic separately. The deterministic coefficient can be compared across choices of stencils.
4. [The Gaussian comparison](WILSON_WIDE_WINDOW_WARD.md) uses exact transversality of the whole vector field before estimating its restoring gauge derivative. The terminal rows on disjoint cubes are then used to compute the joint centered products and pass to the scalar spectrum.

## 3. What is checked

* [Open-cube matrices and noisy rotations](scripts/wilson_chart_row_checks.py) and [algebra](UnifiedTheory/Audit/WilsonChartRowBounds.lean).
* [Linearized gauge equation and quaternion differentiation](scripts/wilson_wide_force_checks.py) and [algebra](UnifiedTheory/Audit/WilsonWideForceBounds.lean).
* [Power counting and constants](scripts/wilson_window_power_checks.py) and [algebra](UnifiedTheory/Audit/WilsonWindowPowerBounds.lean).

Replay with `python3 -B scripts/check_wilson_invariant_return.py` from the project root. The finite tests include negative controls. These and the selected Lean statements leave the probability estimates, uniformity, passage to the infinite system and analytic conclusions for mathematical review. This work does not construct a physical-scale continuum theory or establish a positive mass gap.

