# Doubling the separated charge bound by exchanging marked links

29 December 2026 · Analytic argument for review · [Prior coefficient](WILSON_HALF_POWER_CHARGE.md) · [Fourier estimate](WILSON_SYMMETRIC_SHELLS.md) · [Moving tests](WILSON_MOVING_COLOR_TESTS.md) · [Checks](scripts/wilson_symmetric_color_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonSymmetricColorBounds.lean)

## 1. Result on the selected law

Consider periodic four-dimensional $SU(2)$ Wilson probability with half-trace coefficient $\beta$. Use the [quadratic ball response hypotheses](WILSON_EXTENDED_CHARGE_COST.md#1-main-conclusion). Specifically $|h|\le1$ is gauge invariant, $Q_i$ is the residual of conditional mean at link $i$, $E=\sum_i\|Q_i h\|^2>0$, $n$ is the number of sites, $\log(16n/E)=O(\beta)$, $\beta,R\to\infty$, $1/R=o((\log\beta)/\beta)$ and all periods exceed $4R+8$. Use the [zero-floor definitions](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) of $D,W$, and put
$$
    q=R^2\left\|\sum_i Q_i h\right\|^2/E,\qquad
    \Delta=q/2+2(2D/W-1).
$$
Assume $q\to0$ and $2D/W\le1+o(1)$. Write $r_{ij}$ for midpoint distance in ticks, and $N_R$ for the sum of $\min(r_{ij}^2,R^2)\|Q_iQ_j h\|^2$ on ordered pairs excluding identical, cofacial and consecutive collinear pairs. For $0\le\gamma\le3/10$ the claim is
$$
 \boxed{\displaystyle
          \liminf\frac{\beta}{\log\beta}(\Delta-\gamma N_R/E)
                                     \ \ge\ (1-\gamma)\frac{2}{3\pi^2}.}      \tag{1}
$$
On any subsequence where the left expression before taking its lower limit is bounded above, for $0<a<b\le1/2$,
$$
 \boxed{\displaystyle
     \liminf \frac{\beta}{E\log\beta}\!
       \sum_{\beta^a<r_{ij}<\beta^b} r_{ij}^2\|Q_i Q_j h\|^2
                                  \ \ge\ \frac{4(b-a)}{3\pi^2}.}     \tag{2}
$$
These results have no assumption on the probability of long regular rectangles under selection. They use the two marked links in both orders. The [pointwise gauge capacity](WILSON_SHARP_GAUGE_CAPACITY.md) governs an arbitrary adjoint test at one root. A response derived from one scalar reading has a compatibility between different roots which that capacity does not impose.

## 2. Verification of the inputs

Work on the bounded-above subsequence and take $b<1/2$. For the [test assumptions](WILSON_MOVING_COLOR_TESTS.md#2-inputs-at-one-range-of-radii) choose $b<w<1/2$ and $2w<p<1$. The two power ranges here refer to the coupling, in lattice ticks. The [quantitative moment bounds](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) apply both with error $(\log\beta)/\beta$ and with the larger $\beta^{-p}$. In particular $N_R/E=O((\log\beta)/\beta)$, which includes all the pairs in (5) of the moving-test proof: their distances are at least two and $3\beta^b/2=o(R)$.

By [critical color stability](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling), the normalization $C$ of (1) there in the moving-test proof satisfies $C/E\to1$, and its normalized triples have $\mathcal A=o(1)$. Conditional Bessel at the first link gives (5), since $\|Q_j c_i\|^2\le C^{-1}\|Q_iQ_j h\|^2$ for the separated pairs. The selected small gauge hypothesis is precisely [the selected cube result](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md#1-the-weighted-estimate), using a fixed enlargement and reducing the exponent $\eta$ to absorb constants. Tightness at the inner cutoff follows from [the root estimate (2)](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site). Neither a maximum price estimate on a physical cube nor a power rate for $\mathcal A$ was used.

## 3. Projection onto symmetric arrays

In this section $D_{\rm out}=\beta^b/2$ denotes the upper test radius, distinct from the response $D$. Take the annulus $\mathcal I$ with lower tail distance $2\beta^a$ and upper $D_{\rm out}$. All its midpoint distances lie strictly in the sum in (2) eventually. Its log length is $L=(b-a)\log\beta+O(1)$. The [weak gauge identity and test](WILSON_MOVING_COLOR_TESTS.md#2-inputs-at-one-range-of-radii) give
$$
  8+o(1)=\sqrt{6\beta}\sum_{\mathcal I}\mathbb E
                     \langle M_{ij},K_{ij}\rangle
         =\sqrt{6\beta}\sum_{\mathcal I}\mathbb E
                     \langle M_{ij},\mathscr S K_{ij}\rangle .
$$
The second equality uses $M_{ji}^\top=M_{ij}$ exactly, before taking the expectation. The annulus is symmetric in the two tails. By Cauchy–Schwarz with reciprocal weights and the [deterministic symmetrization](WILSON_SYMMETRIC_SHELLS.md),
$$
      64+o(1)\le
       6\beta\left(\sum_{\mathcal I}r_{ij}^2\|M_{ij}\|_2^2\right)
                                         \frac{8\pi^2+o(1)}{L}.
$$
This proves (2) by [conditional orthogonality (1)](WILSON_MOVING_COLOR_TESTS.md#1-two-identities-and-the-differentiated-tests) and $C/E\to1$. The endpoint follows by sending $b$ upward. For (1), any sequence contradicting it contains a bounded-above subsequence. On such a subsequence use the [overlap comparison](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response) at distances $\beta^a<r_{ij}<\beta^{1/2}$. The error after scaling is $o(1)$, and the retained factor is $1-\gamma-o(1)$. Send $a\downarrow0$.

In particular at $\gamma=3/10$ the lower coefficient is $7/(15\pi^2)$. The [longer interval estimate](WILSON_PAIRED_CHARGE_SELECTION.md#1-a-bound-with-an-explicit-retained-probability) is additive on the disjoint interval above $\sqrt\beta$: under the bounded-above hypothesis the right side of (1) can have a further $(1-\gamma)(2v-1)\liminf p_\beta/(3\pi^2)$ added for each $1/2<v<3/5$. The earlier possibility of saturating the half-power coefficient is excluded already by (1).

## 4. Remaining issue

The correction to the unscaled response is still only a lower bound of order $(\log\beta)/\beta$. The present proof works on a logarithmic interval of length $(1/2-o(1))\log\beta$. A comparable inequality on logarithmic intervals totaling a fixed multiple of $\beta$ would instead force a nonvanishing correction. Extending the moving frames, their derivative estimates, and the selected law control to that range is open. The physical [response hypothesis and reconstruction requirements](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) are separate questions.

