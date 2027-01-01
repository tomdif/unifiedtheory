# A mismatch between one averaged transport and two

28 December 2026 · Analytic argument for review · [Three-choice construction](WILSON_AVERAGED_DETOURS.md) · [Rigidity](WILSON_TRANSVERSE_KERNEL_RIGIDITY.md)

## 1. A lower bound at distances of order $\beta$

Use the [averaged detour formula (1)](WILSON_AVERAGED_DETOURS.md#1-an-explicit-alternative-and-its-cost), with the **same** path prescription for the three basis axes $e$. Write $\mathcal D_e$ for the normalized mean squared distance of its correction to gauge velocities with that prescribed axis at the root. Use $c_0\beta\le\log R\le C_0\beta$ and the selecting hypotheses of the [single-path theorem](WILSON_SINGLE_PATH_OBSTRUCTION.md#1-result). Then
$$
                       \boxed{\displaystyle
                 \liminf\frac1\beta\sum_e\mathcal D_e>0}             \tag{1}
$$
in each of the following cases.

* The probabilities of the original step and the two alternatives are fixed $p_0,p_1,p_2>0$ summing to one, with $p_0>1/2$. Allow any deterministic shortest base paths.
* All three probabilities are positive, including the equal choice. In this case assume that at the selected root every fixed neighborhood has plaquette prices tending to zero in probability. This holds for the [critical triples](WILSON_WEIGHTED_COLOR_CHARGE.md#4-applying-the-result-to-the-critical-coefficients) and transfers to the smoothed weights. Assume also the dispersion condition of §4 for just one orientation. That section gives an explicit deterministic routing satisfying it.

Both versions have the upper bound $O(\beta\log(2+\beta))$ from the averaged construction. For positive unequal probabilities the proof there uses the weighted variance identity $\sum p_j|u_j|^2-|\sum p_j u_j|^2=\sum_{j<k}p_jp_k|u_j-u_k|^2$ in place of equal weights. The lower bound (1) excludes the required $O(1/\beta)$ residual for these prescriptions. It makes no claim about all couplings of the two path choices or all diagonal terms.

## 2. A necessary local matrix identity

Fix a large constant $A_0$, to be chosen below, and $r=\lfloor A_0\beta\rfloor$. Take all sites in $[r,2r]^4$ as samples for [the local test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites). Thus $N\asymp r^4$. If (1) fails on a subsequence with $\sum_e\mathcal D_e=o(\beta)$, then $\beta r^2\mathcal D_e/N=o(1)$ for each axis. On each fixed neighborhood the scalar profile tends to one. Use local path frames from the sample as in [the single-path argument](WILSON_SINGLE_PATH_OBSTRUCTION.md#2-proof). Denote by $T_y$ the average of the adjoint products from the root to the tail at displacement $y$, expressed with that common local input frame, using a fixed link orientation and **without** detours forced by the tested slots.

The proxy in these frames now has, after removal of the scalar Green and profile factors, the blocks
$$
      T_y^\top\operatorname{ad}_e T_z\quad (y\ne z),\qquad
             \operatorname{ad}_{T_y^\top e}\quad(y=z).               \tag{2}
$$
Indeed the choices are averaged independently on the two sides of a pair, whereas the diagonal coefficient uses just one average. Forced replacements at fixed offsets change boundedly many steps, each by a vanishing chord error in probability from local flatness, even with the common frame rotations inserted. Differentiating a product of three-term averages costs a bounded constant per occurrence, since the undifferentiated matrices have norm at most one. The needed weighted sums over their derivatives are bounded by the inverse-square sum along a shortest path and its fixed collar. Thus the proxy satisfies (4) of the local test.

Taking joint subsequential limits over all fixed offsets, the test and [kernel rigidity §1](WILSON_TRANSVERSE_KERNEL_RIGIDITY.md#1-recovering-the-color-kernel-from-two-curls) give, for all distinct $y,z$ and all three axes simultaneously,
$$
              T_y^\top\operatorname{ad}_e T_z
                              =\operatorname{ad}_{T_y^\top e}.       \tag{3}
$$
This step only uses orientation diagonality and decay of the blocks. In particular it does not suppose that averages are rotations. Sum squared Hilbert–Schmidt norms. Since $|\operatorname{ad}_a|_{\rm HS}^2=8|a|^2$ and $\sum_e\operatorname{ad}_e\operatorname{ad}_e^\top=8I$, (3) implies
$$
            8\|T_y\|_{\rm HS}^2
                 \le 8\|T_y\|_{\rm HS}^2\,\|T_z\|_{\rm op}^2 .       \tag{4}
$$
It is enough to show strict contraction at a neighbor and a nonzero average at the sample in the same limiting law.

## 3. Strict contraction and retention of a nonzero matrix

For any one fixed neighbor $z$ of the sample, apply [the good-step estimate](WILSON_AVERAGED_DETOURS.md#2-exponential-attenuation-on-typical-fields) to its base path. The length is at least $3A_0\beta$ for large $\beta$. The failure probability $C e^{-c A_0\beta}$ in the ordinary law stays negligible after multiplying by $4n/F$ by choosing $A_0$ large and fixed. No union over all samples is needed. Thus for some fixed $q<1$ the limiting matrix satisfies $\|T_z\|_{\rm op}\le q$ almost surely.

For the sample itself sum the prices of the two comparison faces of each step on its path, with multiplicities, to obtain $P$. There are $O(A_0\beta)$ entries and each face occurs at most a fixed number of times by shortest routing. The [simultaneous face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound), with sufficiently small constant times the multiplicities as its coefficients, gives
$$
                      \mathbb E_\mu e^{c\beta P}\le e^{C A_0\beta}.
$$
By selection and Markov, $P\le K_0$ with probability tending to one, for a sufficiently large fixed $K_0$.

For the matrix $B$ of a single averaged step let $s$ be the sum of its two prices. Compare each rotation to the original step, using $|\operatorname{Im}V|^2\le2(1-\operatorname{Re}V)$ on the comparison words. By the weighted variance identity,
$$
                    \sigma_{\min}(B)^2\ge1-C_1 s .                 \tag{5}
$$
In fact the variance on a unit vector is bounded above by the mean squared difference from the original output, and each such squared difference is at most eight times its comparison price. Thus $\sigma_{\min}(B)\ge e^{-C_2s}$ for $s\le\epsilon$ with fixed small $\epsilon>0$. For $p_0>1/2$ one also has $\sigma_{\min}(B)\ge2p_0-1$ by the reverse triangle inequality. Enlarging $C_2$ then gives the exponential bound for all $s$. On $P\le K_0$ we obtain
$$
                        \sigma_{\min}(T_0)\ge e^{-C_2 K_0}>0
$$
by multiplication. This contradicts (4) with $y=0$, proving the first case. For equal weights the same conclusion follows if with probability tending to one no comparison step has $s>\epsilon$.

## 4. Avoiding isolated large prices for dispersed shortest paths

Use any one orientation. Require that the maximum fraction of the chosen endpoint paths whose comparison faces include any specified face outside radius $m$ tend to zero as $m\to\infty$, uniformly in the large meshes and roots. The radius is measured from the marked root. All faces are in a box of radius $O(A_0\beta)$.

With selecting probability tending to one this whole box has at most $K_1$ faces of price above $\epsilon/2$, for a sufficiently large fixed integer $K_1$. Indeed for $K_1$ specified distinct faces the simultaneous Laplace bound at coefficient $1/4$ gives probability at most $\exp(-\beta K_1\epsilon/8+C K_1)$. The union costs at most $(C_{A_0}\beta^4)^{K_1}$ before selection, and $4n/F$ suffices for selection. Inside radius $m$ there are no such faces with probability tending to one for each fixed $m$ by the assumed flatness. The average over sampled endpoints of the indicator of meeting any of the remaining faces is at most $K_1$ times the maximum path fraction outside $m$. Take $m\to\infty$ after refinement. This proves the second case of (1).

Here is one explicit prescription. For endpoint $u\in[r,2r]^4$, sort the steps of each axis $\nu$ by the numbers $j/u_\nu$ for $j=1,\ldots,u_\nu$, merging the four lists with a fixed tie rule. After $s$ steps the position differs componentwise from $s u/|u|_1$ by at most a constant. Indeed a cutoff at the last used number $t$ leaves the count on each axis within one of $t u_\nu$, and $|s-t\sum_\nu u_\nu|\le4$. For a face at sum distance $s\ge2$ to be used, the path must pass within a fixed distance of its base at step number $s+O(1)$. For each fixed sum $\sum_\nu u_\nu=O(r)$ this constrains each of the first three endpoint coordinates to an interval of length $O(1+r/s)$. There are $O(r)$ possible sums and the fourth coordinate is then determined. Thus the fraction is $O((1+s)^{-3})$ since the relevant distances are $O(r)$. The construction can use the same sorting for every positive endpoint and extend by signs in the other orthants.

The contradiction comes from the mismatch of (2) in the presence of attenuation. The [shared-anchor correction](WILSON_MATCHED_TRANSPORT.md) instead uses the cofactor to agree with the quadratic expression. Its [local loop theorem](WILSON_SELECTED_CURL_ROTATION.md) does not settle the global bound.
