# A global obstruction for the shared-anchor correction

28 December 2026 · Analytic argument for review · [Construction](WILSON_MATCHED_TRANSPORT.md) · [Local result](WILSON_SELECTED_CURL_ROTATION.md) · [Endpoint test](WILSON_TWO_ENDPOINT_TEST.md)

## 1. A lower bound despite the local rotation result

Use the [selecting assumptions on $c_i,f_i$](WILSON_SINGLE_PATH_OBSTRUCTION.md#1-result), with $c\beta\le\log R\le C\beta$ and all periods greater than $4R+8$. Take exactly the smooth cutoff, infinite Green kernel, deterministic shortest paths to the shared grid anchors, fixed coordinate-order connectors and cofactor diagonal of [the matched construction](WILSON_MATCHED_TRANSPORT.md#2-a-correction-with-a-matched-diagonal). Put $s=\lfloor\beta^{3/10}\rfloor$. For **each** prescribed unit root axis, the normalized squared distance $\mathcal D$ in [the paired-force problem](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test) satisfies
$$
              \boxed{\displaystyle
                         \liminf\frac{\beta}{R s}\mathcal D>0.}      \tag{1}
$$
Thus the global $O(1/\beta)$ test fails for this construction. This does not refute the [typical-site result on finite loops](WILSON_SELECTED_CURL_ROTATION.md). A fixed collection of such loops sees a common local rotation but does not compare its value at two ends a growing cell apart. Nor is (1) a bound on the mass gap itself.

## 2. Many neighboring anchors must disagree

Take $d=\lfloor R/(128s)\rfloor$ and $r=sd$. On the grid of anchors consider the box $[r,2r]^4$, using grid spacing $s$. For each positive neighboring grid edge $(z,z')$ form the loop consisting of the anchor path to $z$, the straight $s$-step segment to $z'$, and the reverse anchor path from $z'$. At least $c_1 d^3$ such edges of directions 1 or 2 have modulo-two length at least $c_2\sqrt{rs}$ in the fine lattice.

Here is the scale check for [the translated-square argument](WILSON_PATH_DISAGREEMENT.md#1-many-edges-have-long-comparison-loops). A square of $j=\lfloor d/3\rfloor$ grid steps has fine filling area at least $s^2 j^2$ by projection. Summing its $4j$ comparison cycles modulo two leaves its boundary. If each comparison cycle had fewer than $s\sqrt{j}/2$ edges, filling each at cost at most its squared length by the short-cycle lemma there would contradict this area. The threshold is smaller than the shortest period. There are at least a constant times $d^4$ translated squares and a grid edge lies on at most $2j$ such boundaries. This proves the count. Choose $M\asymp d^3$ distinct edges per root using a common list size, fixed without observing the field.

Put $\eta=1/256$. For each chosen edge take all integer offsets
$$
    h\in\{0,\ldots,\lfloor \eta s\rfloor\}^4,\qquad
    u=z+s\mathbf1+h,\qquad v=z'+s\mathbf1+h ,
$$
where $\mathbf1$ is the four-vector of ones. Test the straight path from $u$ to $v$ of length $s$. Write $Q$ for its adjoint product, $P_u$ for the anchor path to $z$ followed by its prescribed connector to $u$, and $P_v$ for the corresponding path via $z'$. Set
$$
         R_u=\operatorname{Ad}_{P_u},\quad R_v=\operatorname{Ad}_{P_v},
             \qquad a_u^0=R_u^\top e,\quad a_v^0=R_v^\top e .
$$
The comparison product $R_u Q R_v^\top$ still has at least $c_3\sqrt{rs}$ links occurring just once. In fact away from the grid segment, an odd edge of the original cycle occurs just once because both anchor paths are shortest. The old segment, new connectors and new segment affect only $O(s)$ distinct links.

There are $N\asymp d^3 s^4\asymp r^3 s$ tests. Each endpoint separately has bounded multiplicity because the little offset boxes are disjoint for distinct grid points and the grid degree is bounded. Fine path overlap is $O(s)$, since for either possible direction and each starting displacement along it there are boundedly many paths from that start. By [conditional contraction and transfer to the selecting density](WILSON_PATH_DISAGREEMENT.md#3-transfer-to-the-squared-color-weight), which uses only single occurrences and the update assumption on $c_i$,
$$
   \big\|\mathbb E_* R_u Q R_v^\top\big\|_{\rm op}\to0,\qquad
                 \mathbb E_*|a_u^0-Q a_v^0|^2\to2 .               \tag{2}
$$
Indeed the contraction factor before the density transfer is at most $\exp(-c_4\sqrt{rs}/\beta)$ since a nineteenth of the single occurrences can be separated. The offset sampling is deterministic given the root and test index.

## 3. The two endpoint matrices

The [endpoint theorem](WILSON_TWO_ENDPOINT_TEST.md#1-a-necessary-transport-equation) uses local blocks even on these sparse samples. To verify the hypotheses one needs only that fixed neighboring endpoints reached from a **common** anchor have close transports in a common local frame. This need is much weaker than comparing paths from different anchors.

Use the notation $T_y$ for the unmodified convex average at site $y$, without the slot omissions. For either endpoint $y=u,v$ and any fixed offset from it, the connector from a shared anchor can be compared to the connector to $y$ with a fixed short extension by sliding at most a fixed number of extra links across $O(s)$ steps in the coordinate order. The comparison is filled by $O(s)$ faces within radius $C s$ of $y$. For offsets where an anchor is not shared, the total unshared interpolation weight is $O(1/s)$ by the Lipschitz bound on the grid weights.

For precision, a single adjacent slide uses a fixed number of strips each of length $O(s)$ with bounded multiplicity. For a fixed offset compose boundedly many such comparisons. The expected sum of prices in any one resulting filling in the selecting law satisfies
$$
                \mathbb E_* \sum_{\rm filling} S_p
                                   \le C(s/\beta+s^4/N).          \tag{3}
$$
Indeed the list of all such fillings at one root has at most $C Ns$ entries and multiplicity at most $C s^4$ by the bounded endpoint multiplicities. Apply [the simultaneous Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with the multiplicities divided by $C' s^4$ so all coefficients are at most $1/4$. Its log moment is at most $C Ns/s^4$. Selection by $|f_i|^2$ adds at most $\log(4n/F)=O(\beta)$, giving (3) by Jensen. Boundedly many choices of offset, step and relevant anchor cost only fixed constants. By the chord triangle inequality the mean squared discrepancy is $O(s^2/\beta+s^5/N)=o(1)$. Varying the detours to omit the tested links of a fixed stencil costs a bounded number of local plaquette chords, which vanish as well.

Consequently in the common frame at $y$ each block in the two local stencils converges in difference to
$$
           \delta_{\mu\nu}G_\infty(x-x')
                        \operatorname{ad}_{\operatorname{cof}(T_y)^\top e}.
$$
Here $x,x'$ label the local tail offsets. All scalar cutoffs are one. Off the diagonal this follows from $T_y^\top\operatorname{ad}_e T_y$ and the cofactor identity. On the diagonal it follows from that same cofactor in the coefficient and convergence of the pole coordinate to one as in [the single-path proof](WILSON_SINGLE_PATH_OBSTRUCTION.md#2-proof). Thus $K G_\infty K=K$ acting in the scalar slots and $K_{ll}=6$ give the proxies
$$
             A_y=6\operatorname{ad}_{a_y},\qquad
                    a_y=\operatorname{cof}(T_y)^\top e .
$$
They satisfy (2) of the endpoint test by the [inverse-square tube bound](WILSON_MATCHED_TRANSPORT.md#3-spatial-and-configuration-derivatives). The cofactor is polynomial with bounded derivative on contractions.

## 4. Contradiction for each unit axis

If (1) failed, on a subsequence $\mathcal D=o(Rs/\beta)$. Then
$$
           (\beta+s^2) r^2\mathcal D/N
                                  \le C\beta\mathcal D/(rs)=o(1).
$$
All endpoint hypotheses hold. Hence $\mathbb E_*|a_u-Q a_v|^2\to0$ by (3) there and $\|\operatorname{ad}_a\|_{\rm HS}^2=8|a|^2$.

But the interpolation weight on the specified anchor at either offset is at least $(1-\eta)^4\ge1-4\eta$. Thus $\|T_y-R_y\|_{\rm op}\le8\eta$. For a unit $e$ choose unit orthogonal vectors with cross product $e$. Apply the cross-product formula for $\operatorname{cof}(T_y^\top)$ to those vectors. Since both matrices are contractions the difference of the two resulting cross products is at most $2\|T_y-R_y\|_{\rm op}$. It follows that $|a_y-a_y^0|\le16\eta$. The triangle inequality gives
$$
              \limsup\left(\mathbb E_*|a_u^0-Q a_v^0|^2\right)^{1/2}
                             \le32\eta=1/8 ,
$$
contradicting (2). This proves (1). Neither a different deterministic shortest path to each anchor nor an accurate local test on fixed loops can remove this particular discrepancy. The proof uses the dominant individual anchor weights on the small offset boxes. It does not cover arbitrary transport matrices.
