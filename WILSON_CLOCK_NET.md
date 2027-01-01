# Finitely many clocks at each physical scale

27 December 2026 (New York) · Conditional proof for review · [Variance on an interval](WILSON_CLOCK_VARIANCE.md) · [Six shapes](WILSON_SIX_SHAPES.md) · [Inverse logarithm](WILSON_INVERSE_LOG.md)

## 1. A finite grid

In the [six-shape and time-window table](WILSON_SIX_SHAPES.md#1-statement), for each spatial triple at $P=P_j$ one can replace the entire time interval by a finite grid of times $v$. Use the following spacing in the dimensionless coordinate $v/P$, including the gaps at the endpoints:
$$
            \operatorname{mesh}\le c_0/P^2 .                      \tag{1}
$$
Here $c_0>0$ is sufficiently small depending only on the reference pressure bound and the fixed numeric table. Include the symmetric cube at the first row. Thus $O(P^2)$ tested clocks per shape suffice. In the tail one need not know $c_0$ if using any $o(P^{-2})$ spacing. The tested times may depend on the physical shape and the reference estimates. They are chosen before taking the fine mesh limit.

With this change both the summable test (1) of the six-shape argument and [the average condition (1)](WILSON_INVERSE_LOG.md#1-averages-of-the-tested-covariances) imply the same selected physical gap under the same analytic and field hypotheses. The quantitative constants in the curvature estimate may increase by an absolute factor. The covariance bounds on the finite lists remain open.

## 2. Why a large thermal jump cannot hide between grid points

Fix a target time $t$ in physical units for a use of the variance bound. These target times stay inside their table interval with fixed slack. This includes $t/P\in[1/5,24]$ for the first two corners of each interpolation, with rescaling to the proper row as in [the mixed-grid argument](WILSON_SIX_SHAPES.md#3-four-sided-interpolation-at-each-scale). In particular the table always contains $|v/t-1|\le 1/4096$ for the required $t$. Let $p_v(i)\propto e^{-v E_i}$ be the thermal probabilities on the fixed spatial box, $Y(v)$ the corresponding log trace. Uniformly in these targets and $|a-1|\le1/4096$,
$$
   M=1+Y(t/8)-Y(2t)\le C P^2,\qquad
                 t\,\mathbb E_{p_{at}} E\le C P^2.                  \tag{2}
$$
Use convexity to bound the second expression by $2 Y(at/2)/a$. For all the indicated earlier clocks the shortest period is at least a fixed positive multiple of $P$. Bound the log trace by the full log partition above bulk and the latter by the volume times the pressure on that shortest cube. The [quadratic estimate (4)](WILSON_SIX_SHAPES.md#2-two-scalar-pressure-comparisons) at the reference scale proves (2).

Set $L=2048\sqrt M$. At each grid point $a=v/t$ in $|a-1|\le 1/(2L)$, use the clipped estimate (2) of [the clock comparison](WILSON_CLOCK_VARIANCE.md#2-a-family-of-clipped-moments). For successive grid points $a<b$,
$$
 \|p_{at}-p_{bt}\|_{\rm TV}
       \le \mathbb E_{p_{at}}(1-e^{-(b-a)tE})
       \le (b-a)t\,\mathbb E_{p_{at}} E\le1/16 .                   \tag{3}
$$
Indeed the normalization after reweighting only increases the unnormalized weights, so the total mass lost is an upper bound on TV. Use (1)–(2) in the last step, with $t/P$ uniformly bounded away from zero.

Compare a first grid point with each later one in the interval. If their TV is at most $1/4$, the direct two-center estimate in [the reweighting proof §3](WILSON_CLOCK_VARIANCE.md#3-reweighting-on-a-short-interval) reduces the square-root distance to $26\sqrt{189d_j}<1/16$ on the tail. Adding (3) for one more grid step keeps TV below $1/4$. Hence the square-root estimate holds for the whole list by induction.

Choose grid points bracketing $1-1/(4L)$ and $1+1/(4L)$ on their outer sides, still within $1\pm1/(2L)$. Such points exist eventually by (1)–(2). The affinity between thermal probabilities can only increase when an interval of endpoint times is shrunk. Indeed its negative log is
$$
     \tfrac12[Y(a t)+Y(b t)]-Y((a+b)t/2),
$$
whose partial derivatives have the asserted signs by convexity. Thus the bound on the square-root distance applies at the required **symmetric** endpoints as well. Use §4 of the clock comparison with $h=1/(4L)$ in place of $1/(2L)$. This costs a factor four in the variance estimate. No change to the recurrence or the posterior comparison is required.
