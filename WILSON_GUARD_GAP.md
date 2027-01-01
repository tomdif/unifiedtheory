# From disagreement on alternating bands to a physical gap

27 December 2026 (New York) · Conditional continuum proof for review · [Exact cubes](WILSON_EXACT_CUBE_CRITERION.md) · [Sparse sizes](WILSON_SPARSE_CUBE_GRID.md) · [Conditional sampling](WILSON_GUARD_RECOVERY.md) · [Band propagation](WILSON_GUARD_PROPAGATION.md) · [Agreement](WILSON_GUARD_AGREEMENT.md)

## 1. A binary test on an ordinary four-cube

Use the common-coefficient rectangular limits, transfer and selected-field assumptions in [§1 of the exact-cube argument](WILSON_EXACT_CUBE_CRITERION.md#1-what-would-suffice). The size parameter $P$ is physical. At the fine cutoff the four-cube has side $s$, $16\mid s$. Only **one** of the following records is required at each prescribed size, on sufficiently fine meshes or on a subsequence on the same extraction at that size. Take
$$
       0<d\le1,\quad u=\log(100/d^2),\qquad
        8\mid k,\quad k\ge260u,\quad
             \tau=e^{-u},\qquad\phi=26u/k .
$$

* **Fine cuts.** Use $k\le s$ complete spatial cuts at times $\lfloor i s/k\rfloor$, $0\le i<k$. No sampled history is required for this choice.
* **Bands of a field at fixed resolution.** Use [the sampled history assumptions](WILSON_GUARD_RECOVERY.md#1-the-conclusion) at level $h$ with $r=PD_h$ integral and divisible by 16, $s=rD_N/D_h$. On $Y=U_h$ keep all links with starting times within circular distance $w$ of $\lfloor ir/k\rfloor$. Require $16wk\le r$, with positive integer $w$. Take $w$ sufficiently large that
$$
              C_h r^4 e^{-c_h w}\le k^{-8} e^{-12u},               \tag{1}
$$
using constants covering both errors in §2. Include V14 for four separated targets. All sampling and admissibility hypotheses must hold on the requested segments of the actual calendar. There is no reflection-positivity assumption on $Y$.

Call the two records consisting respectively of all even and all odd indices $\mathcal A,\mathcal B$. The new **open input** is a lower bound on how often two binary readings disagree. For every pair of events $A$ on $\mathcal A$ and $B$ on $\mathcal B$, require
$$
   \boxed{\quad m=\tfrac12[\Pr(A)+\Pr(B)]\in[\tau,1/2]
               \quad\Longrightarrow\quad
               \Pr(A\triangle B)\ge \frac{52u}{k}\,m .\quad}       \tag{2}
$$
One can instead use the [conditional repeat condition (3)](WILSON_GUARD_AGREEMENT.md#3-one-reader-and-a-conditional-repeat). There are no pins in (2), no simulator prescribed for sampling a conditional law and no preferred dependence on spatial location. One may use gauge-invariant events if the conditional and sampling kernels preserve the invariant spaces used in §2.

Then the mesh lower limit $D(P)$ of the full opposite-pair covariance supremum in the exact-cube argument is at most $d^2$ on the stated extraction. This implication is uniform in the two tests. The estimates concern all allowed measurable binary readings, including those chosen anew at each mesh.

## 2. Proof on a finite cube

For the fine record the ordered cut marginal has cyclic density proportional to the product of transfer kernels with the given successive time increments. Its conditional law at a cut given its two neighbors is independent of the other cuts. This proves the independence hypothesis in [the propagation proof](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance) with error zero. The four quarter positions are exact. For the intermediate record use [the band estimate (4)](WILSON_GUARD_INFORMATION.md#3-marginal-on-spaced-time-bands) and (1) for that hypothesis.

In the intermediate case simulate the four fine cuts by separate kernels from the four corresponding bands. By [V17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#4-removing-many-levels) with the relabelled levels starting at $h$, the joint TV error is at most $C_h r^4e^{-c_h w}$. Explicitly use the radii of [the separator proof §3](WILSON_GUARD_RECOVERY.md#3-the-whole-hidden-separator-has-a-nearby-posterior) about each cut. They fit in the bands and meet the four-target separation requirement because the four distances are at least $r/4$. Increasing $C_h$ covers the width thresholds. Each bounded fine test now has a conditional mean in $[-1,1]$ on its own two bands. The covariance changes by at most six times the TV error, by estimating the joint expectation and both means separately and using independence of the simulation noises. With gauge symmetry one may take the true conditional marginals given the local lists as the four separate kernels at each step. Indeed marginalization and conditioning compare each to its approximating local kernel with no greater mean TV error, so this change costs at most four further copies of the original error. Absorb this in $C_h$.

By [the level-set argument](WILSON_GUARD_AGREEMENT.md), (2) gives the required variance test with $\eta=16\tau$ and $\gamma\ge256u^2/k^2$. The two index supports are $\{0,k/4\}$ and $\{k/2,3k/4\}$ and have circular distance $k/4$. The propagation estimate gives
$$
            D_s\le 26e^{-u}+6k^{-8}e^{-12u}\le 32 e^{-u}< d^2 .    \tag{3}
$$
For fine cuts omit the second term. This proves the claimed implication.

## 3. How small a disagreement is relevant?

For a dense tail of physical sizes take, for example,
$$
      d(P)=10^{-10}/[(\log P)\log\log P].
$$
This satisfies [the summation condition (2)](WILSON_EXACT_CUBE_CRITERION.md#1-what-would-suffice) on a sufficiently late tail, by comparison with $\sum_{j\le n}1/(j\log j)$. Use the fine record and take any admissible $k$. A choice of order $P$ leads to relative error $O(\log\log P/P)$ in (2), while order $\log\log P$ with a sufficiently large multiplier requires a constant relative error. One can even let $k$ grow with the mesh. These are different hypotheses on different records.

Alternatively on [the sparse list](WILSON_SPARSE_CUBE_GRID.md) take $d=d_j$ there. Use just the intermediate bands when they fit. For fixed $h$, at all sufficiently late doublings it suffices to set
$$
         w=\lceil C'_h\log(2r)\rceil,\qquad
         k=8\left\lfloor\frac{r}{128w}\right\rfloor .
$$
Indeed $u=O(\log j)=O(\log\log P)$ and the constant in $w$ can ensure (1). The required relative disagreement $52u/k$ is now $O_h((\log P)\log\log P/P)$. The discrepancy from (1) is only an additive error in (3). At early sizes one must actually meet the width and grid requirements, or supply the fine-cut test or another bound there. The initial entropy constant in the sparse list depends on the starting size. A claim about an arbitrary unknown starting scale at a preset resolution would require attention to this dependence.

Either full set of hypotheses gives the sufficient covariance bounds. By the linked entropy and purity arguments **one fixed** physical length $P_{\rm good}$ then gives a selected physical gap at least $1/(30P_{\rm good})$ with their geometric and reconstruction hypotheses. In particular, if that conclusion fails under the other inputs, the binary comparison (2) must fail somewhere on each such sufficient list. On the fine dense-tail version there must be arbitrarily large failures, at sizes where the covariance lower limit is too large. They exhibit bits on disjoint interlaced records with minority probability exceeding $(1-\phi)\tau$ and relative error below $2\phi/(1-\phi)$. The bits can depend on the entire torus, the bare parameters and the resolution.

No bound of the form (2) on the actual interacting Wilson measures has been proved here. The locality estimate averages over true conditioning data and alone leaves open the predictive power across alternating bands.
