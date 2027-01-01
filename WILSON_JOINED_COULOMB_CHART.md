# A joined Coulomb chart on Wilson cubes of side up to $b^{3/4-\varepsilon}$

29 December 2026 · Proof for review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Smaller-scale inputs](WILSON_SUBLINEAR_WINDOW.md)

## 1. What extends

Consider the isotropic four-dimensional $SU(2)$ Wilson law with half-trace coefficient $b=B^2$. On an open cube of $L$ vertices per side take the internal bonds, open vertex difference $D_0$, curl $d$ and $T=d^*\Delta_2^{-1}$. For any fixed $0<\delta<1/4$ put
$$
    g=B^{-1},\qquad s=\lfloor B^{1-\delta/4}\rfloor,\quad
    13s\le L\le C B^{3/2-\delta},\quad M=1+\lceil(L-1)/s\rceil .
$$
Thus the exponent in the title is $3/4-\delta/2$. Smaller cubes already have the local construction. Use a periodic Gibbs state on the infinite lattice or an even periodic rectangle with shortest period at least $C_* L\log(2b)$ for a sufficiently large fixed constant.

[The assembly theorem](WILSON_CHART_ASSEMBLY.md) gives a single small representative on this cube, outside an event of probability smaller than every fixed inverse power of $b$, with
$$
   U^C_e=e^{g a_e},\quad D_0^*a=0,\quad
    \|a\|_\infty\le 2 B^{\delta/500},\quad
    \|T^*a\|_\infty\le C M^2\log^2(2B) B^{\delta/500}.
$$
Each individual scaled log has bounded moments of every fixed order. The transformation is unique upon rooting inside the stated small region. The small parameter for its derivative is a logarithm times the size of the **unscaled two-form primitive**, which satisfies $d^*T^*(g a)=g a$. This can be small where $gL$ is large.

[Local tests](WILSON_LONG_PATCH_MOMENTS.md) of the curvature retain the inverse-square estimate through $s$, now in one common large gauge. [Products along coordinate segments](WILSON_LONG_SEGMENT_PRODUCTS.md) of length $n\asymp L$ differ from identity in this chart by at most $C_p \log^C(2B)g n/\sqrt s$ in fixed moments, which tends to zero in the stated range. The allowed class has a bounded number of segments, bounded width and bounded multiplicity. For ordinary closed paths the chord estimate is gauge invariant.

## 2. Structure

1. [An open product rule](WILSON_PRIMITIVE_GAUGE.md) puts the derivative on a vertex multiplier before applying an inverse gradient. This controls uniqueness and removes a small residual divergence.
2. [An overlap estimate](WILSON_OVERLAP_ROTATION.md) tracks the missing faces through artificial walls. It gives a gradient bound inversely proportional to distance from those walls.
3. [Coarse rotations](WILSON_COARSE_FRAMES.md) align neighboring small gauges. A coordinate path comparison costs at most linearly many elementary square errors. Interpolating the aligned frames yields a bounded primitive and a small error to which step 1 applies.
4. [The differential](WILSON_LARGE_FRAME_DERIVATIVE.md) uses the same product rule on the operator restoring the Coulomb condition. The feedback acts on differences of the generator, with an inverse-gradient estimate on the entire large cube.

## 3. Checks and scope

* [Open incidence and two gauge inverses](scripts/wilson_primitive_gauge_checks.py) and [selected algebra](UnifiedTheory/Audit/WilsonPrimitiveGaugeBounds.lean).
* [Path ordering and artificial walls](scripts/wilson_coarse_frame_checks.py) and [selected algebra](UnifiedTheory/Audit/WilsonCoarseFrameBounds.lean).
* [Four overlapping boxes](scripts/wilson_chart_assembly_checks.py) and [selected algebra](UnifiedTheory/Audit/WilsonChartAssemblyBounds.lean).
* [Exponent budgets and ordered products](scripts/wilson_chart_scale_checks.py) and [selected algebra](UnifiedTheory/Audit/WilsonChartScaleBounds.lean).

Run `python3 -B scripts/check_wilson_invariant_return.py` to replay the finite checks and Lean files. The analytic estimates and their uniformity require independent review.

The chart covers a larger region than the one on which the earlier local energy calculation was established. Its construction alone does not improve the power in the spectral bound. In particular neither a continuum construction at a physical distance nor a positive lower spectral bound follows from the existence of the chart.

