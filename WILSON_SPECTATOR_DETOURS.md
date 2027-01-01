# Restoring a third direction by detours through untested links

27 December 2026 · Proof for review · [Midpoint domination](WILSON_MIDPOINT_DOMINATION.md) · [Three-dimensional estimate](WILSON_SPATIAL_FORM_BOUND.md) · [Gradient application](WILSON_GRADIENT_INVERSE_COST.md)

## 1. Bare Wilson curvature

Use the [signed curvature conventions](WILSON_CURVATURE_FORM_BOUND.md#1-a-bound-before-any-blocking), now using all directions in $\mathcal D_U$. Fix a deterministic list $|c_x|\le1$. For $0<\epsilon\le1$, integer $1\le L\le c\epsilon\sqrt b$ and fine periods at least $\max(2,L)$, there are weights $0\le W_x(U)\le C$ with
$$
 \boxed{\begin{aligned}
  \left|\sum_x c_x\operatorname{Im}U_{x,\mu\nu}\cdot(h(x)\times k(x))\right|
    &\le \epsilon\!\!\sum_{f=h,k}\big(\mathcal D_U(f)+L^{-2}\|f\|^2\big)
                       +\sum_x W_x(|h(x)|^2+|k(x)|^2),\\
         \mathbb E W_x &\le C e^{-c\epsilon^2 b/L}.
 \end{aligned}}                                                       \tag{1}
$$
It holds simultaneously for all adjoint vectors and uses just derivatives in the three directions transverse to $\mu$. In all formulas $\sum_{f=h,k}$ means two terms including multiplicity. Interchanging axes gives a second choice. The constants are absolute.

Use $\mu$ as time and fix one crossing. Choose a spatial direction $\lambda\ne\nu$. Color the circle of $\lambda$ coordinates so that no consecutive coordinates, including across the seam, share a color. Two colors suffice for an even circle. For an odd circle alternate two on all but its last site and use a third there. Use one color at a time. Test the slots $A$ consisting of all $\nu$ links with origins of the chosen color. All other spatial slots form $B$.

Apply [the conditional midpoint bound](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) to the entire tested list given the auxiliary $Z_B$. On every untested spatial slot use $\widehat Z$. For each **tested** slot at $x$ use the following unit quaternion instead,
$$
       R_{x,\nu}=\widehat Z_{x,\lambda}
                  \widehat Z_{x+\hat\lambda,\nu}
                  \widehat Z_{x+\hat\nu,\lambda}^{-1}.
$$
All three links are untested by construction. Denote the resulting spatial connection by $R$, using its adjoint for vectors. The difference from the first slice $X$ obeys
$$
  |R_{x,\nu}-X_{x,\nu}|
          \le |1-U_{x,\lambda\nu}|+
                        \sum_{e\ {\rm on\ detour}}|\widehat Z_e-X_e|.
                                                                         \tag{2}
$$
This follows from the product identity for the spatial face and the triangle inequality between unit products. There is no additional temporal loop in (2).

Conditionally on $Z_B$ apply [the three-dimensional estimate (1)](WILSON_SPATIAL_FORM_BOUND.md#1-statement) to the direct sum $(h,k)$ on that whole slice with allowance $\epsilon/12$, setting the potential to zero on the other colors. Use the symmetric off-diagonal matrices of [the plane proof](WILSON_CURVATURE_FORM_BOUND.md#2-proof-by-using-untested-directions-as-the-connection). Move the differences back to $X$ with
$$
     |f(x)-\operatorname{Ad}_{R_{xy}} f(y)|^2
        \le 2|f(x)-\operatorname{Ad}_{X_{xy}} f(y)|^2+
                                      8|R_{xy}-X_{xy}|^2|f(y)|^2 .
$$
The discrepancy prices, summed on incident edges, obey [the simultaneous bound (5)](WILSON_SPATIAL_FORM_BOUND.md#4-nonnegative-costs-on-the-same-scale) with an absolute $K$. Indeed the pointwise bound
$|\widehat Z_e-X_e|\le |Y_e-X_e|+|\zeta_e|/\sqrt b$ and (2) reduce their squares to bounded row and column sums of the spatial and temporal face chords squared and $|\zeta_e|^2/b$. Use [the joint face inequality](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) and the elementary Gaussian integral over the independent four-vectors. The actual discrepancy squares are bounded by four even for a large Gaussian. The row and column counts stay bounded across periodic seams.

Use (6) of that three-dimensional estimate with allowance $\epsilon/6$ on the resulting nonnegative term, including its constant multiplier. Its length hypothesis holds on decreasing $c$ in (1). Sum over at most three colors, and over the disjoint time slices. The indicators have the required bound on their means, and the errors are bounded by constants. Finally take conditional expectation of the weights given $U$. The inequalities hold in matrix order before taking this expectation, so all tests remain allowed. This proves (1). In particular no tested slot was used to generate the connection in the sub-Gaussian comparison.

## 2. Coarse law

Use the same stack and notation as in [the signed coarse curvature estimate](WILSON_SIGNED_COARSE_CURVATURE.md). Require fine periods divisible by $N$ and at least $N\max(2,L)$, with
$$
         b\ge P,\qquad 1\le L\le\sqrt b/P
$$
for an integer $L$ and a sufficiently large polynomial $P=C N^a$. Fix an allowance $\epsilon$ in $(0,1]$ with $\epsilon^{-1}$ bounded by a prescribed polynomial in $N$, allowed in the choice of $P$. For arbitrary deterministic $|c_x|\le1$, simultaneously for all $h,k$ on the final lattice,
$$
 \begin{aligned}
  \left|\sum_x c_x\operatorname{Im}V_{x,\mu\nu}\cdot(h(x)\times k(x))\right|
    &\le\epsilon(\mathcal D_V(h)+\mathcal D_V(k))
               +\sum_x(P/L^2+W_x)(|h(x)|^2+|k(x)|^2),\\
           0\le W_x(V)&\le P,\qquad \mathbb E W_x\le P e^{-b/(P L)} .
 \end{aligned}                                                          \tag{3}
$$
In particular the usual assumption of fine periods at least $\sqrt b$ suffices on increasing $P$. The weights are for the actual output law.

Use [the linear expansion (2)](WILSON_SIGNED_COARSE_CURVATURE.md#2-linear-identities-on-a-bounded-neighborhood) and its test replacements, reserving a quarter of $\epsilon$ for those replacements. Apply (1) above to the bare lists. For the centered pin lists apply [the three-dimensional estimate](WILSON_SPATIAL_FORM_BOUND.md) directly on the finest three-dimensional slices conditional on all earlier levels. The finest connection is already known and unused positions may be set to zero. The tests, extended to the finest lattice in the section and rotated back, can depend arbitrarily on the whole sample as [in the plane argument](WILSON_SIGNED_COARSE_CURVATURE.md#4-applying-the-plane-estimates). For both applications use inverse-polynomial allowances small enough that after the coefficient sums and copying, at most another quarter of $\epsilon$ is used for $\mathcal D_V$. The control of $L$ can be tightened by an inverse polynomial after these allowances have been chosen. The deterministic costs are at most $P/L^2$ per final site since copying changes square sums by $N^4$. The exceptional weights have the bounds in (3) since all counts, including multiplicities, are polynomial in $N$.

Here it is important to control the remaining **unsigned** errors simultaneously. They are bounded by coefficients $Q_x$ multiplying the endpoint squares. Before applying an expectation these coefficients obey (5) of [the nonnegative potential estimate](WILSON_SPATIAL_FORM_BOUND.md#4-nonnegative-costs-on-the-same-scale) with $K$ polynomial in $N$. For detail, the following list suffices.

* The remainder of the linear expansion is bounded by sums of squared deviations from the canonical lift and final face chord squares. In the ordered frames, use the bounded-patch face comparison squared and Cauchy on the patch. The $C^{J+1}$ terms arising from iteration and their bounded reach cost polynomial row and column sums.
* Moving one test to a signed term costs its squared amplitude times a polynomial by the elementary product inequality. The signed amplitudes are bounded by original face chords and pin amplitudes $|\eta_e|$, with $|\eta_e|^2\le 2p_e/\alpha_e$. The number of occurrences in either direction is polynomial.
* Returning the copied differences to $\mathcal D_V$ costs just the squared discrepancies from the lift at the incoming fine links, with the polynomial overlap from the lists.

The [joint bound on prices and deterministic chord comparisons](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) therefore imply the assertion by the row and column criterion following (6) of the nonnegative estimate. Volumes do not enter. Apply (6) on the four-dimensional final torus with allowance $\epsilon/2$. This gives just another $P/L^2$ plus terms with mean at most $P e^{-b/P}$. Average the weights given $V$ and enlarge $P$ to obtain (3).

## 3. General covariant Taylor forms

For $R$ satisfying the two hypotheses in [the covariant Taylor estimate](WILSON_COVARIANT_TAYLOR_FORM.md#1-reduction-to-a-signed-first-variation), under the assumptions of §2 above there are weights with
$$
 \boxed{\begin{aligned}
       |\langle a,R(V)a\rangle|&\le\epsilon\|D_V a\|^2+
                           \sum_x(P/L^2+W_x)\sum_i|a_i(x)|^2,\\
          0\le W_x(V)&\le P,\qquad\mathbb E W_x\le P e^{-b/(P L)} .
 \end{aligned}}                                                        \tag{4}
$$
In the [row gauge computation](WILSON_COVARIANT_TAYLOR_FORM.md#2-taylor-expansion-in-a-separate-frame-at-each-row) and [first variation](WILSON_COVARIANT_TAYLOR_FORM.md#3-structure-of-the-linear-terms), reserve a third of the allowance for replacing the tests. All unsigned costs left over are bounded by (4) of that note times a polynomial, namely a deterministic convolution of the final chord squares with polynomial exponential weights. On the original torus that convolution has polynomial row and column sums and the same joint exponential estimate with polynomial $K$. Thus the nonnegative estimate (6) applies to each of the four components with another third of the allowance. The signed first-order terms now use (3) above with the last third, distributed across the finite list after allowing for the polynomial coefficient bound. As in [the repetition argument](WILSON_COVARIANT_TAYLOR_FORM.md#4-returning-to-the-original-torus), all probabilistic estimates here are on the original torus. The weights work for every truncation since only the deterministic coefficients in that finite list vary. Send the truncation radius to infinity. This proves (4).

The improvement over a fixed-site exponential moment is that the coefficient $P/L^2$ is deterministic, even for vectors concentrated on atypical fields. Only the explicitly bounded exceptional term remains to be paid using a stronger norm.

