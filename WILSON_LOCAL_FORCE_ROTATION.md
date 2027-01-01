# A collective rotation of the nonlinear Wilson forces at typical sites

28 December 2026 · Analytic result for review · [Construction](WILSON_MATCHED_TRANSPORT.md) · [Variance proof](WILSON_TRANSPORTED_SCORE_VARIANCE.md) · [Open global target](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test)

## 1. Local result at physical range

Take the [shared-anchor correction (1)](WILSON_MATCHED_TRANSPORT.md#2-a-correction-with-a-matched-diagonal), with its full kernel on the interior of a box of radius proportional to $R$, $c\beta\le\log R\le C\beta$. Use the [selecting weight bounds (2)](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites), with no hypothesis on the size of the residual. For each marked link sample $x$ uniformly in a lifted box $[r,2r]^4$ about its root, $\beta^5\le r\le R/64$. More generally use any deterministic list there of at least $c_1 r^4$ distinct sites.

Write $X_l=\sqrt\beta\,D_l S$ in the left frame of slot $l$. Transport any fixed finite list of slots near $x$ to the frame at $x$ by fixed short path products $L_y$ to their tails. Put $\mathcal X_l=\operatorname{Ad}_{L_y}X_l$. Denote by $T_x$ the shared contraction at the sampled site without omissions, and by $Z$ the actual correction for the root axis $e$. Then in the selecting law
$$
 \boxed{\displaystyle
      d\mathcal X_l[Z]-
           [\,\operatorname{cof}(T_x)^\top e,\mathcal X_l\,]
                            \ \longrightarrow\ 0
                          \quad\text{in probability}.}              \tag{1}
$$
The derivative on the left is the full directional derivative including the local transport paths. The force list is tight. Thus any smooth function of this list invariant under simultaneous rotations has derivative along $Z$ tending to zero in probability. This holds in particular for pairwise inner products of these transported forces. For sampling the whole box the local rotation axis has norm at least $1/4$ on a fixed positive fraction of sites by [the anchor plateau estimate](WILSON_MATCHED_TRANSPORT.md#4-the-frame-is-nonzero-on-a-fixed-fraction-of-each-large-annulus).

The operator $Z$ obeys the exact signed Wilson estimate and acts coherently on these local observables. Equation (1) does **not** control its distance to a gauge velocity over all links. The argument is at a typical sampled site, including sites far from the root. There is no claim of a uniform-in-site error small enough to sum over a physical volume.

## 2. Factorization of the force sum

Write $z_l=Z_l U_l^{-1}$ for the left components. With $A=\operatorname{ad}_e$ and $Y_l$ from [the transported score estimate](WILSON_TRANSPORTED_SCORE_VARIANCE.md#1-row-bound), we show
$$
                \sqrt\beta\, z_l=T_l^\top A Y_l+o_{\Pr_*}(1)       \tag{2}
$$
for any fixed output offset. Here $T_l$ omits its own link, and $\psi_l=1$ for the outputs under consideration. By [the sparse-strip estimate](WILSON_SPARSE_ROUGH_STRIPS.md#4-two-uses-of-the-common-event), any fixed neighborhood of $x$ is unmarked with probability tending to one. We may use that event whenever making a comparison in probability.

On the diagonal, in $q=U_l m_l^{-1}=(t,u)$ the actual left velocity is $|\Sigma_l|[a_l,q] q^{-1}$. Since $X_l=\sqrt\beta|\Sigma_l| u$ and $|q-1|\le C/s$ at an unmarked site, replacing the scaled velocity by $g_{ll}T_l^\top A T_l X_l$ costs at most $C|X_l|/s$, by the cofactor identity. The normalized forces have uniformly bounded selected second moments even at slots chosen deterministically per root and sample, by [the singleton version of the ordered estimate](WILSON_ORDERED_FORCE_SUMS.md#1-a-triangular-integration-by-parts).

On distinct slots, first remove the $k$ omission from the output transport $T_l^{(k)}$. The changes are confined to the fixed tubes around the at most 16 output paths. For $|x_k-x_l|\le M$ with $M$ fixed, the change is $O_M(1/s)$ on an unmarked patch at $x$. Outside this range the sum of the absolute Green coefficients along the tubes is at most $C/M$ by the dyadic count in [the path derivative estimate](WILSON_MATCHED_TRANSPORT.md#3-spatial-and-configuration-derivatives). Thus the tail costs at most $C/M$ in selected first moment by the singleton estimate. Take $M\to\infty$ after refinement.

Now factor $T_l^\top A$ out. For the remaining changes $T_k^{(l)}-T_k$ on the input side, clip these differences radially in operator norm at $C/s$. This is exact on the unmarked event near $l$ even for distant $k$, by the [location of the changed detours](WILSON_MATCHED_TRANSPORT.md#3-spatial-and-configuration-derivatives). The clipped matrices still omit $k$ and use only the fixed input tubes. The ordered estimate alone would cost $O(\log R/s^2)$ in the squared error, which need not vanish. We must account for how many distant input paths can use the output link.

For fixed output and input let $I_{lk}$ indicate that the output belongs to the enlarged tubes around any of the input paths. By the ordered estimate, applied to $X_k$ and summed over its fixed number of separated classes, the normalized squared cost at a given root and output is bounded before averaging by
$$
    \frac C{s^2}\sum_k I_{lk}(1+|x_k-x_l|)^{-4}
       \left(\|f_i\|^2+\beta^{-1}\sum_j\|D_j f_i\|^2\right).        \tag{3}
$$
This display uses the unnormalized contribution of $f_i$ to the selecting integral. The sums inside parentheses do not depend on $l$. For each dyadic distance $d\le r$ there are $O(r^4)$ possible inputs and for each at most $O(d)$ outputs at that distance on the tubes. Dividing by the sample size, the shell costs $O(d^{-3})$, using distance one also for the closest slots. For $d>r$ there are $O(d^4)$ inputs with $O(r)$ relevant outputs each, costing $O(r^{-3})$ per shell. Thus the average of the coefficient sum is at most $C(1+r^{-3}\log R)=O(1)$. Sum (3) over roots and normalize by $F$ to get $O(s^{-2})$. This proves (2).

## 3. The derivative reduces to a free stencil on a transported source

In what follows $K=d^*d$ denotes the scalar curl Hessian, acting on orientations as in [the compatibility test](WILSON_LOCAL_FORCE_COMPATIBILITY.md). Set $B_k=\psi_k T_k X_k$, a color in the root frame, extended by zero to the infinite lattice in the lifted coordinates. Thus $Y=G_\infty B$ with the scalar inverse on each orientation.

In the local common frame the derivative of the force divided by $\sqrt\beta$ is $K+O(1/s)$ entrywise on its fixed stencil at an unmarked site. This follows from the smooth local Hessian at identity and bounded fillings of the fixed paths by unit faces. Derivatives of the frame rotations multiply unscaled forces of size $O(1/s)$ there. By (2) and [the row variance bound (1)](WILSON_TRANSPORTED_SCORE_VARIANCE.md#1-row-bound), the error against the scaled velocities is $o_{\Pr_*}(1)$ since $|Y_j|/s=o_{\Pr_*}(1)$ at each needed offset. Also $T_j\operatorname{Ad}_{L_{y_j}^{-1}}=T_x+O(1/s)$ there, including the omitted link. Thus
$$
             d\mathcal X_l[Z]=T_x^\top A (K G_\infty B)_l
                                             +o_{\Pr_*}(1).         \tag{4}
$$
Each factorization uses only finitely many nearby output slots. In particular no configuration derivative of the chosen velocity is taken.

## 4. Recovering the source by gauge conservation

For the ordinary infinite lattice let $D$ be the vertex difference and $\Delta$ the positive scalar Laplacian. Put $P=I-\Delta/12$, a lazy walk, and $g_m=\frac1{12}\sum_{j=0}^{m-1}P^j$ acting on each orientation. For fixed integer $m$ the finite convolution identity is
$$
            K g_m B=B-P^m B-Dg_m D^* B .                           \tag{5}
$$
Indeed $K+DD^*=\Delta$ on links. The gauge conservation identity for the **actual** force at a vertex is
$$
       \sum_{k\ {\rm out}} X_k
                     -\sum_{k\ {\rm in}}\operatorname{Ad}_{U_k^{-1}}X_k=0,
$$
obtained by varying the Wilson action under a gauge at that vertex. At every fixed displacement of the sampled site the source $B$ therefore has $D^*B=o_{\Pr_*}(1)$. In fact $\psi=1$ there and one can factor the common transport at the vertex out of the sum with error $O(1/s)$ times finitely many tight forces by spatial coherence. Thus the last term of (5) tends to zero at fixed $m$.

The other two errors have uniform bounds, with no passage through an independent Gaussian field:
$$
        \mathbb E_* |(P^m B)_l|^2+
        \mathbb E_* |(K(G_\infty-g_m)B)_l|^2\le C/(1+m)^2 .         \tag{6}
$$
To prove this, apply the [ordered estimate](WILSON_ORDERED_FORCE_SUMS.md#1-a-triangular-integration-by-parts) to the two rows, including the deterministic orientation coefficients, and sum with the selecting weights. Their squared row sums are $O((1+m)^{-2})$. Indeed their Fourier multipliers are $p^m$ and $\widehat K\,p^m/\widehat\Delta$, respectively, where $p=1-\widehat\Delta/12$. The matrix fraction has norm at most one since $0\le\widehat K\le\widehat\Delta I$. Also $|p|\le 1$ with equality only at zero, where $p=1-\Theta(|\xi|^2)$. Integrating $|p|^{2m}$ over the four-dimensional frequency cube proves the bound by Parseval. Restriction to the support of $\psi$ can only decrease the row squared sums.

First refine with fixed $m$, then send $m$ to infinity in (5),(6). This gives $(K G_\infty B)_l=B_l+o_{\Pr_*}(1)$. At the output $B_l=T_x\mathcal X_l+o_{\Pr_*}(1)$. Substitute in (4) and use the cofactor identity to prove (1).

## 5. Why the mass conclusion does not follow

The test controls the change of finitely many nearby forces in probability, under dense sampling in the stated boxes. It bypasses the mismatch of the [single-path](WILSON_SINGLE_PATH_OBSTRUCTION.md) and [independently averaged](WILSON_ATTENUATED_FRAME_OBSTRUCTION.md) formulas. To use the [critical-mode criterion](WILSON_CRITICAL_MODE_EXCLUSION.md) through the [paired-force route](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test), one still needs a global estimate on the velocity modulo gauge gradients, or a comparably strong bound on its signed pairing with the derivative of the color reading. In particular the map from velocity to force derivative can have small singular values, the spatially varying rotations have to be compatible with one set of vertex parameters, and convergence in probability does not bound a sum with a growing total weight. The non-strict physical inequality, zero-atom exclusion and reconstruction hypotheses remain separate questions.
