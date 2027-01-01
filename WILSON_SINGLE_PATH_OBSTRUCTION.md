# Failure of the single-path Green correction on the interacting Wilson field

28 December 2026 · Analytic argument for review · [Original proposal](WILSON_ROOTED_FORCE_PAIRS.md#2-a-family-that-survives-and-has-the-same-differential) · [Checks](scripts/wilson_path_rigidity_checks.py)

## 1. Result

Use the periodic four-dimensional $SU(2)$ Wilson measure as in [the local force test](WILSON_LOCAL_FORCE_COMPATIBILITY.md). Let $c_i$ and $f_i$ satisfy
$$
 \begin{gathered}
 C=\sum_i\|c_i\|^2>0,\qquad
       \sum_{i,k}\|Q_k c_i\|^2+\sum_i\|f_i-c_i\|^2=o(C),\\
 |f_i|\le1,\quad F=\sum_i\|f_i\|^2,\quad
 \log(16n/F)=O(\beta),\quad
             \sum_{i,k}w_k\|D_k f_i\|^2=o(\beta F).
 \end{gathered}
$$
These are necessary properties in the proposed [critical sequence](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) with its [smoothed triples](WILSON_WEIGHTED_COLOR_CHARGE.md#2-a-weighted-smoothing-inequality-at-arbitrary-coupling). In that application $|c_i|\le1$ by conditional Bessel and the smoothing is a Markov resolvent. The statement here applies to other weights satisfying the displayed bounds as well, including constant unit weights.

Take integer scales $r\to\infty$ with $\sqrt r/\beta\to\infty$ and $\limsup\log r/\log R<1$. For example on $\log R\ge c\beta$ one may take $r=\lfloor R^a\rfloor$ for **any fixed** $0<a<1$. Use the following recipe.

* In the [rooted force formula (2)–(3)](WILSON_ROOTED_FORCE_PAIRS.md#2-a-family-that-survives-and-has-the-same-differential), use the [Dirichlet kernel and logarithmic profile](WILSON_COLLECTIVE_ROTATION.md#1-a-model-retaining-the-longitudinal-constraint). Thus $G$ acts separately in each orientation and $\phi_l$ averages the scalar profile at the endpoints.
* Fix one deterministic path from the root to each tail for each orientation. The paths may depend on the marked link. To avoid the two forbidden links in a pair, detour locally around any occurrences by the other three sides of a face avoiding both, as in the proposal. Also avoid the link in a diagonal term. Allow any such deterministic detours. The **base** paths for a given slot are the same across its pairings.
* Each base path uses any unoriented edge at most once. Require, uniformly for tails $y$ in and within any fixed distance of $[r,2r]^4$ in root coordinates,
$$
       \sum_{k\in P_{y,\mu}} (1+|x_k-y|)^{-2}=o(\sqrt\beta).         \tag{1}
$$
For example every shortest path to these sites on the cover satisfies the stronger $O(1)$ bound, as its remaining length is its remaining coordinate distance in the sum norm. Arbitrary deterministic choices among shortest paths are allowed. No common tree is required.

For this recipe and any fixed unit root axis, let $\mathcal D$ be the mean squared distance in [the paired-force residual test](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test), normalized by $F$. Then
$$
                 \boxed{\displaystyle
                      \liminf\frac{\beta}{r}\mathcal D>0 .}         \tag{2}
$$
In particular the desired $\mathcal D=O(1/\beta)$ fails by at least a diverging factor. This is a bound on this specific correction to the gauge velocity. One may always choose the zero correction instead. Equation (2) says nothing comparable about the physical mass.

## 2. Proof

Suppose along a subsequence $\beta\mathcal D/r\to0$. Use the base paths for link orientation 1. For each root choose $N=\lfloor c_0 r^3\rfloor$ of the long comparison edges supplied by [the square argument](WILSON_PATH_DISAGREEMENT.md#1-many-edges-have-long-comparison-loops), taking $c_0>0$ sufficiently small. One can use distinct tails by losing at most a factor two. Denote a selected edge by $(x,x+v)$ where $v$ is one of the first two positive unit vectors. This sampling satisfies (3) of [the local force test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites). Pass to a further subsequence with $\log r/\log R\to a<1$. At every fixed displacement from these samples $\phi_l\to\lambda=1-a>0$ uniformly.

For offsets $y$ write $L_y$ for the short path product from $x$ to $x+y$, using a fixed coordinate order and $L_0=1$. Define
$$
           R_{y,\mu}=\operatorname{Ad}_{P_{x+y,\mu} L_y^{-1}}
$$
from the common local color frame to the root. This uses the original base path. In the local frames form the proxy blocks at $k=(x+y,\mu)$ and $l=(x+z,\nu)$,
$$
   \widehat B_{kl}
      =\delta_{\mu\nu}\tfrac12(\phi_k+\phi_l)\,G_{x+y,x+z}\,
                        R_{y,\mu}^{\top}\operatorname{ad}_e R_{z,\nu}. \tag{3}
$$
This includes the diagonal. These blocks are smooth functions of the links. A derivative of an adjoint path costs at most a fixed constant per occurrence at the differentiated link. Thus (1) and the finite short paths imply (4) of the local test. This argument only differentiates the **proxy**, used to construct test scalars. In the exact integration by parts the pair coefficients still omit both tested links.

Here are the other checks on the proxy. The actual $B$ in (1) of the local test is given by the [paired integration by parts](WILSON_PAIRED_FORCE_ROTATION.md#1-an-exact-family-of-subtractions), with the factor $1/\beta$ outside. Its block norms have the required decay by the Green bound. On fixed distinct slots, the detours in the actual blocks change paths only by insertions of conjugates of plaquettes in a fixed patch around $x$. This costs $o_{\Pr_*}(1)$ in chord by [local flatness](WILSON_LOCAL_FORCE_COMPATIBILITY.md#2-flat-patches-and-force-statistics-in-the-selecting-law), regardless of the lengths of the remaining segments. On the diagonal, in the pole coordinate $q=U_k m_k^{-1}$ the exact skew form pairs two scalar derivatives by $2\,da\wedge dL\wedge dx_{a_k}/v_{\rm sph}$ in the notation of [the diagonal formula](WILSON_PAIRED_FORCE_ROTATION.md#2-diagonal-terms-without-a-pole-denominator). At $q=1$ this gives $(D L)^\top\operatorname{ad}_{a_k}D a$ in the left multiplication frames. In a fixed patch $q\to1$ in probability, since each staple differs from its own link by a plaquette chord. The diagonal coefficient is bounded everywhere, and the same local comparison of detours applies. Hence (3) replaces every required block with error $o_{\Pr_*}(1)$.

All hypotheses of [local compatibility (5)](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites) now hold. On every finite neighborhood of the sampled tail the Green kernel tends to $G_\infty$, since the box boundary recedes. Thus [the kernel rigidity argument](WILSON_TRANSVERSE_KERNEL_RIGIDITY.md#3-passing-from-a-random-patch-to-this-identity) applies in each orientation. In particular the expected squared difference between $R_{0,1}$ and $R_{v,1}$ tends to zero. Allowing $v$ to depend on the sample costs only a sum over two fixed offsets. But $L_v=U_{(x,x+v)}$, so
$$
       R_{0,1} R_{v,1}^{\top}
        =\operatorname{Ad}_{P_{x,1}\,U_{(x,x+v)}\,P_{x+v,1}^{-1}} .
$$
By [conditional adjoint contraction (4)](WILSON_PATH_DISAGREEMENT.md#3-transfer-to-the-squared-color-weight), the expectation of the same squared difference tends to **six**. This contradiction proves (2).

## 3. What the obstruction leaves open

The proof concerns this family under the stated growth and path conditions. It does not give a lower bound for a convex average of different path corrections. In fact (3) then contains averages of products of rotations and the inference from equality of the kernels to equality of two individual rotations need not hold. Pair-specific choices beyond the local detours, corrections mixing link orientations, and genuinely field-dependent transport also require separate analysis. The local compatibility test continues to constrain any of these when its assumptions hold.

The [transverse Gaussian calculation](WILSON_COLLECTIVE_ROTATION.md) tests the common first differential of many such prescriptions. That calculation remains compatible with (2) because it makes no estimate of the transport discrepancy over a growing family of long loops.
