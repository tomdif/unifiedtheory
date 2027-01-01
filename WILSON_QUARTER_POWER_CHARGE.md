# The logarithmic color estimate up to the quarter-power radius

28 December 2026 · Analytic argument for review · [Earlier rate](WILSON_LOGARITHMIC_CHARGE.md) · [Equality case](WILSON_CRITICAL_MODE_EXCLUSION.md) · [Finite diagnostics](scripts/wilson_growing_charge_checks.py)

## 1. Improved coefficient

On full periodic four-dimensional $SU(2)$ Wilson lattices with coefficient $\beta$ for half the trace, take $\beta,R\to\infty$, $\sqrt{\beta}=O(R)$ and periods greater than $4R+8$. Let $c_i$ be real color triples indexed by positive links, transforming under the adjoint at the initial vertex and invariant at every other vertex. Suppose $C=\sum_i\|c_i\|^2>0$. Use $x_i$ for link midpoints and $Q_k$ for identity minus conditional mean at link $k$. Assume for each fixed $0<\theta<1/4$ that the total **unscaled** plaquette price on a cube of radius $4\lfloor\beta^\theta\rfloor$ about the starting vertex tends to zero in probability for the joint law $|c_i|^2\,d\mu_\beta/C$. Then
$$
 \boxed{\displaystyle
   \liminf_{\beta\to\infty}\frac{\beta\mathcal A}{\log\beta}\ge
              \frac{1}{6\pi^2},\qquad
   \mathcal A=\frac1C\sum_{i,k}
           (1+\min(|x_i-x_k|^2,R^2))\,\|Q_k c_i\|^2 .}              \tag{1}
$$
The [growing moment proof](WILSON_GROWING_ROOT_FLATNESS.md) supplies the hypothesis for the colors of the gauge-invariant critical readings in [the earlier reduction](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs), with its logarithmic size condition. Thus the lower bound replaces the coefficient $1/(9\pi^2)$ obtained by controlling the full squared force. It is still compatible with $\mathcal A\to0$.

## 2. Proof

Normalize $C=1$ and pass to a sequence with $\beta\mathcal A=O(\log\beta)$, since only such sequences matter for (1). Fix $0<\alpha<\theta<1/4$, $l=\lfloor\beta^\theta\rfloor$, $M=2^{\lfloor\alpha\log_2\beta\rfloor}$. At each root use the [localized smoothing estimate](WILSON_LOCAL_COLOR_SMOOTHING.md#1-the-localized-inequality) on the box at radius $l$, with $m$ fixed large, $\delta>0$ fixed small, and the same cutoff $\chi_i$ as in the [interior force test](WILSON_INTERIOR_FORCE_TEST.md#1-scope). Indeed the squared chord sum $E_{4l}$ used there is twice the unscaled price. Write $f_i$ for the smoothed triples. They retain their gauge covariance. We have
$$
  \sum_i\|f_i\|^2\le1,\qquad
  \sum_i\|f_i-c_i\|^2=o(1),\qquad
  \sum_i\|D_{B_{2l}(i)} f_i\|^2=O(\log\beta).
$$
In particular $\sum_i\mathbb E\chi_i^2|f_i|^2=1-o(1)$ by the assumed convergence in probability. By [the iteration (4)](WILSON_INTERIOR_FORCE_TEST.md#4-integration-and-iteration), there is $\sigma>0$ with
$$
        \sum_i\mathbb E\chi_i^2 |f_i|^2 E_{16M}(i)=O(\beta^{-\sigma}).
$$
Consequently restricting to $\mathcal G_i=\{E_{16M}(i)\le\beta^{-\sigma/2}\}$ retains $1-o(1)$ of the cutoff squared mass. There is no use of a power rate in the hypothesis on the *larger* box.

On $\mathcal G_i$, the [overlapping-shell rotations](WILSON_SHELL_GAUGE_FRAMES.md#1-radial-cost-from-total-action) give a linear map from the root generator to the link velocities with squared operator norm in inverse weights at most $(2\pi^2+o_m(1))/\log M$. Indeed their curvature error in norm is $O_m((1+\log M)^{1/2}\beta^{-\sigma/4})$. All affected links are in the smoothing set. By the [adjoint differential identity](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant),
$$
         8 |f_i|^2\le\frac{2\pi^2+o_m(1)}{\log M}
                   \sum_{k\in B_{2l}(i)}\omega_{ik}|D_k f_i|^2 .
$$
For weakly differentiable $f_i$ the identities for each individual vertex generator hold almost everywhere by gauge covariance and differentiation in the form domain. Since there are finitely many generators at each mesh, one may use their linear combinations pointwise.

Multiply by $\chi_i^2$ and integrate over $\mathcal G_i$, summing over $i$. Use positivity to drop the restriction on the right and then the localized gradient estimate. This gives
$$
        8(1-o(1))\le \frac{2\pi^2+o_m(1)}{\log M}
               \frac{(6+o_{\delta,m}(1))\beta\mathcal A}
                    {1-C_1(\delta+m^{-1})-o_{\delta,m}(1)} .
$$
Taking the lower limit, then $\delta\downarrow0$ and $m\to\infty$, gives $2\alpha/(3\pi^2)$ since $\log M/\log\beta\to\alpha$. Take $\alpha\uparrow1/4$, choosing $\theta$ strictly between $\alpha$ and $1/4$ before each limit. This proves (1).

## 3. What this resolves

The [lower tail for action](WILSON_ROOT_ACTION_FLOOR.md) rules out extending the same vanishing total-action hypothesis to radius comparable to $\beta^{1/4}$ for the critical triples. The proof above uses only powers strictly below that exponent. There is no optimality claim for the constant in (1). In particular the action obstruction does not exclude estimates using averaged or renormalized curvature at larger scales.

In the [non-strict response argument](WILSON_CRITICAL_MODE_EXCLUSION.md), a uniform positive lower bound on $\mathcal A$ for the relevant triples would exclude the critical alternative. The factor $(\log\beta)/\beta$ in (1) tends to zero. Neither the required uniform estimate nor the non-strict response input and the other physical-limit assumptions are proved here. This is an estimate on refining Wilson measures, not a construction of a continuum theory.
