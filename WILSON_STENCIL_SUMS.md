# Sums of arbitrary bounded local Wilson readings

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Two-source calculation](WILSON_THRESHOLD_INSERTION.md) · [Local link coordinates](WILSON_SPARSE_LINKS.md) · [Dirichlet boxes](WILSON_DIRICHLET_VARIANCE.md) · [Checks](scripts/wilson_stencil_sums.py) · [Record](data/wilson_stencil_sums.json)

## 1. What the additional assumptions buy

Use the scheduled $SU(2)$ Wilson reference cubes at fixed period index, with **all** the assumptions of [Separated insertions, including §§6–10](WILSON_THRESHOLD_INSERTION.md#6-an-additional-choice-of-calendar-gives-saturation). In particular use the slowly changing calendar, the marked representation before its final integral estimate, and the sampling and repair bounds on those same histories. This is an analytic consequence proposed for review. We do not infer these hypotheses from an arbitrary choice of bare coupling.

At each lattice site take a bounded number of real gauge-invariant readings $A_i$ of modulus at most one, of links in a fixed-radius neighborhood of the site. Measurable discontinuous tests are allowed. The functions, supports within that neighborhood and real weights can be chosen anew at each mesh, separately at each site. Put
$$
     Y=\sum_i w_i(A_i-\mathbb E A_i),\qquad \sum_i w_i^2\le1 .
$$
Let $\mathcal E$ be any record of links at minimum distance tending to infinity in ticks from the used neighborhoods. With $d_{\rm BL}$ tested against functions bounded by one with Lipschitz constant at most one, we obtain
$$
 \begin{aligned}
   &\sup_i\sum_j|\operatorname{Cov}(A_i,A_j)|\le C,\\
   &\boxed{\displaystyle
    \mathbb E\,d_{\rm BL}(\mathcal L(Y\mid\mathcal E),\mathcal L(Y))\to0 .}   \tag{1}
 \end{aligned}
$$
If $\max_i|w_i|\to0$, one can replace the second law inside (1) by the centered normal of variance $\operatorname{Var}Y$, including variance tending to zero. The statements extend to a fixed number of such sums by the same argument. They include, for example, thresholded traces of any fixed-size loop, real functions of several overlapping loops and sums of indicators of prescribed local patterns. A local stencil remains fixed in **lattice** units.

On a slab of width $r$ with $n-2r\to\infty$, every uniformly bounded uniformly Lipschitz function of these sums, centered to give $F$, has $\nu_F(E\le\theta_n)\to0$ for every $\theta_n\downarrow0$ in ticks. Use [the positive pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) at a diverging free gap $g\le(n-2r)/2$ with $g\theta_n\le1$. Absolute low-energy weight is meant throughout. For [overlapping histograms](#7-joint-histograms-and-overlapping-counts), total variation allows arbitrary bounded tests.

## 2. Smooth a fixed stencil at the healthy cost

For the intermediate distances in the two-source argument we need the improved fine cost $H_N^{o(1)}$ from [§7 there](WILSON_THRESHOLD_INSERTION.md#7-a-sharper-fine-cost-for-a-single-bit). Integrating the entire stencil in a single unconstrained conditional ratio with a coarse global derivative bound would lose this improvement.

Instead order all links of the fixed stencil and **resample each once**, in that order, from the one-link Wilson conditional distribution. Let $D_i$ be the expected final reading as a function of the initial field. All links read at the end have been resampled. Thus in the product integral the reading is independent of the initial links. Each factor is the normalized density
$$
        k_s(q)=\frac{\exp(b q\cdot v_s)}
                     {\int_{S^3}\exp(b u\cdot v_s)\,du}.
$$
Here $v_s$ is the sum of six staples using already updated links and the remaining original links. Both $q$ and $u$ are unit quaternions. Each step preserves the Wilson law and commutes with exterior gauge transformations. Hence $D_i$ is gauge invariant and bounded by one. It is real analytic in the initial links by the integral formula. For separated enlarged stencils, a simultaneous sweep preserves every product expectation with one reading per stencil, and its conditional expectation given the initial field factors into the $D_i$. In particular the mixed second moments are exact. This argument needs no continuity of $A_i$.

Include all vertices of the affected plaquettes in the support of the **initial** mark. For a healthy initial field all six staples at each link to be updated differ from that original link by at most $C\tau_N=o(1)$, using the notation of [the fine-cost calculation](WILSON_THRESHOLD_INSERTION.md#7-a-sharper-fine-cost-for-a-single-bit). There is a constant $c_*>0$, depending only on the stencil size, such that the probability that some $|v_s|<3$ in the sweep is at most $C e^{-c_* b}$. Indeed, while all deviations of previously updated links from their originals are below $\epsilon$, each current staple differs from its original value by at most $3\epsilon$ by the product norm bound. The new maximizer differs from the original link by at most $C'(\epsilon+\tau_N)$ when this is small. The conditional probability of a fixed deviation $a>0$ from the maximizer is $O_a(e^{-c_a b})$ for $|v_s|\ge3$ by the spherical density. Iterate the error recursion $\epsilon\mapsto C'(\epsilon+\tau_N)+a$ for the fixed number of steps, choosing $a$ sufficiently small in advance.

Use ordered link increments with $j\le q_N$ directions and $M'=C\tau_N(1+C)^{h_N}$ as in that calculation. At a fixed real path of sampled links with all $|v_s|\ge3$, complex radii $c/(j\sqrt b M')$ change each staple sum by at most $C c/\sqrt b$. The sampled links are integration variables held fixed. In each numerator and denominator cancel the same exponential of the perturbation paired with the real maximizer $u_s=v_s/|v_s|$. For small fixed $c$ the complex integrand is then bounded by
$$
        C\prod_s k_s(q_s)
                       \exp\!\left(Cc\sum_s\sqrt b\,|q_s-u_s|\right).
$$
Its integral over these paths is bounded by a stencil constant using the spherical moment estimate successively from the last step. On the complementary **fixed set of paths**, use radii $c/(j b M')$, which require no lower bound on any $|v_s|$. The absolute value is bounded by $C\prod_s k_s(q_s)$ there. Both path sets are defined at the real starting point and kept fixed during differentiation. Cauchy's formula therefore bounds the ordered derivative by
$$
             C(Cj\sqrt b M')^j+C e^{-c_* b}(Cj b M')^j
                         \le H_N^{o(1)} .
$$
The case $j=0$ uses the original sup bound. This proves the same healthy input as for one threshold. All remaining fixed-stencil costs are harmless under the stated calendar, including $\exp(C_{\rm stencil}\,\mathrm{supportExponent}_N)$.

## 3. Uniform absolute tails

Write $C_{ij}=\operatorname{Cov}(A_i,A_j)$, $r$ for the distance of their bases and $Q=\log H_N$. Repeat [the aligned two-source argument §§8–9](WILSON_THRESHOLD_INSERTION.md#8-two-marked-copies-at-an-intermediate-stop) for $D_i$ from §2. The inputs are the degree-three constant column, the fine cost, exact separated moments and the sup bound. The cutoffs and the signed-gas proof are unchanged. This yields the same bound (18) there for translates of an identical reading at the aligned displacement $s$. We explain the transfer step since a general stencil need not be even under time reversal.

Use an axis attaining the maximum displacement as time. Give both readings the same fixed padded width $2u$ about their bases with the stencils strictly interior. Decompose each centered reading into its even and odd parts under reflection about its own central slice. Before centering the parts still have sup norm at most one. Their insertion operators are respectively self-adjoint and skew-adjoint, by reversing the strip in its kernel integral. Thus the axial autocovariance of each part, **in absolute value**, is a positive sum with matrix element weights $|J_{ab}|^2$ and factors $\lambda_a^{j-2u}\lambda_b^{n-j-2u}$. Indeed the odd part has a common minus sign. Pairing the two orders gives monotone decrease from $2u$ to $n/2$. Cauchy–Schwarz at distance $r$ bounds each mixed covariance by the geometric mean of the two absolute autocovariances, also with transverse translation by unitarity. These are bounded by the corresponding aligned values at $s$ of [§10](WILSON_THRESHOLD_INSERTION.md). The reflected pieces are themselves fixed-stencil marks, so this uses the preceding aligned estimate only four times.

Consequently in the range $b^{1/300}\le r\le e^{Q^{30}}$ the absolute row cost tends to zero, by the shell sum in §10 there. The smaller junction still gives $k<N$ since $Q^5=b^{o(1)}$. The intermediate power costs $b^{-9/1200+o(1)}$. Above that interval the proof of (10) there gives $O(r^{-6})$. We need uniform summability also for smaller diverging $r$.

### The small distances

For $r<b^{1/300}$ and disjoint fixed stencil cubes, take connected measured graphs consisting of all positive links in each cube. Use a fixed tree gauge in each. The [cycle coordinate argument §§3–5](WILSON_SPARSE_LINKS.md#3-cycle-coordinates-and-the-boundary-shift) compares the joint reading law, to total variation error $O(L^{-1/2})$, with the readings of the linear cycle coordinates under the finite Gaussian curl projection $P$, where $L=\lfloor(b/2)^{1/29}\rfloor$. Here is the extra step to specify the reference law in that comparison.

The cycle rows can be represented by a fixed linear map $M$ on the faces of each cube, by filling its fundamental cycles in the cube. In the translated packing of that argument choose a translation with both cubes strictly interior and with expected shift and trace loss bounded by $C/L$ in squared units. Such a translation exists by averaging (6) there and the packing rank estimate, since the probability of missing these fixed cubes is $O(1/L)$. In the comparison with the independent Dirichlet ranges, the measured centered Gaussian covariance is $M Q_{\rm box}M^*$ per color, with $Q_{\rm box}$ the projection on the packing. Its eigenvalues are bounded below by a positive stencil constant by the right inverse (5) there. The two cubes use disjoint edges, so the right inverse works also when they are in the same box. The difference $M(P-Q_{\rm box})M^*$ is positive semidefinite with trace $O(1/L)$. Interpolating the Gaussian densities in these fixed dimensions costs $O(1/L)$ in variation. Inverting the tree gauge means exponentiating the corresponding linear fundamental cycle vectors divided by $\sqrt b$ and evaluating the original reading. This last map may be arbitrary measurable. Gauge invariance makes subsequent random rotations unnecessary.

In these Gaussian variables the reading on either cube is invariant under common color rotation. Its projection on each linear functional is therefore zero by rotational averaging. For two standard Gaussian vectors with cross matrix $K$ the covariance of any two such centered readings is bounded in modulus by $\|K\|_{\rm op}^2$. Indeed diagonalize $K$ by separate orthogonal transformations and expand in orthonormal products of Hermite polynomials. At each total degree $a$ the contraction has norm at most $\|K\|_{\rm op}^a$, the degrees below two vanish, and $\|K\|_{\rm op}\le1$. The marginal standardizations have bounded norm by the right inverse above. Thus the Gaussian covariance is bounded by a constant times the sum of $|P_{fh}|^2$ over pairs of faces in the two fixed cubes. By [the Gaussian tail estimate](WILSON_COUNT_BANDS.md#3-small-nonzero-momenta) this has row tail $O(J^{-4})$ beyond $J$ larger than twice the stencil diameter, up to adjusting that lower cutoff by a fixed factor. The small-distance comparison costs $O(b^{1/75-1/58})=o(1)$. Finitely many overlapping offsets cost a bounded amount. This proves
$$
 \lim_{J\to\infty}\limsup_{n\to\infty}
     \sup_i\sum_{j:\,\operatorname{dist}(i,j)\ge J}|C_{ij}|=0,     \tag{2}
$$
as well as the first bound in (1).

## 4. Projecting on the fixed walls

Pack boxes of fixed side $J$ as in [Dirichlet variance §2](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition) with a uniformly random translation. Let $\mathcal B$ denote the frozen links, all except interiors. Discard the terms whose entire stencil cube is not strictly inside one box. The expected squared coefficient mass discarded is $O(J^{-1}+J/n)$, so the cost in mean square averaged over translations tends to zero by (2). Let $Y_*$ denote the retained sum. We claim
$$
    \lim_{J\to\infty}\limsup_n
       \mathbb E_{\rm tr}\operatorname{Var}(\mathbb E[Y_*\mid\mathcal B])=0 .
                                                                    \tag{3}
$$
For terms in distinct boxes the covariance of conditional means equals the original covariance by conditional independence. For bases at a fixed displacement the probability of this case tends to zero in the indicated limits. Cut the row sum at a large fixed distance, then use (2) on the complement. The absolute contribution to (3) vanishes, using $2|w_iw_j|\le w_i^2+w_j^2$.

Within a single box the conditional mean of a retained mark depends only on the boundary links of that box. Every plaquette containing an interior link has all its links in the closed box. The wall graph is connected. Fix its spanning tree and take as coordinates $B$ the scaled principal logarithms of the remaining tree-gauged links. The conditional mean is a function of $B$ by gauge invariance of the kernel integral. We analyze one mark at a time with this **same** choice of wall coordinates.

For each fixed $J$, §3 applied to the two disjoint graphs of the stencil cube and the wall compares the joint law of $(A_i,B)$ in variation to
$$
                    (f_i(M_i g),M_\partial g).
$$
Here $g$ is the three-color finite Gaussian curl, $M_i$ gives the fundamental cycle coordinates of the stencil, $M_\partial$ those of the wall, and $f_i$ evaluates the reading after the tree-gauge reconstruction. All linear cycle maps are applied separately per color. A wall cycle can be filled in the closed box since it is contractible **in the box**. For fixed $J$ the constants for this comparison are finite. One detail is that the comparison randomizes the wall root by a common conjugation. For the displayed Gaussian pair that extra rotation does not change the law by simultaneous color rotation invariance and invariance of $f_i$. Logarithms of reconstructed wall products agree with their Gaussian input except on a probability tending to zero at fixed $J$ by the principal branch radius $\pi\sqrt b$. This explains why the comparison is valid even for tests of $B$ itself.

Write $a_i(B)$ for the conditional expectation under the original law and $h_i(B)$ for the one in this Gaussian pair. If the joint variation error is $\epsilon$, then
$$
                  \mathbb E|a_i(B)-h_i(B)|\le 2\epsilon .
$$
Test the joint and marginal comparisons by the sign of this difference, with factors $A_i$ and $h_i$, respectively. Both means are bounded by one. Thus **each** within-box covariance of conditional means differs by $o_{n;J}(1)$ from the corresponding Gaussian covariance of conditional means. Only single-mark comparisons with the same wall were used, even for overlapping marks. There are $O_J(1)$ entries per row in this part.

For that Gaussian covariance, let $P_\partial$ be the one-color orthogonal projection onto the span of the rows of $M_\partial P$ in the underlying standard face coordinates. Let $Q_j$ be the one-color Dirichlet projection of this box. Then
$$
                P_\partial\preceq P-Q_j .
$$
Indeed every interior edge field vanishes on the wall, so its curl pairs to zero against every filling of a wall cycle. To represent the covariance of the two conditional means, use Gaussian vectors sharing the projection $P_\partial$ and with independent complements. Their cross covariance in the two local coordinate sets is $M_iP_\partial M_k^*$ per color. The same Hermite estimate as in §3, with uniformly bounded local standardizations, bounds the absolute covariance by $C\|M_iP_\partial M_k^*\|_{\rm HS}^2$, including $i=k$. In one box,
$$
 \begin{aligned}
 \sum_{k\ {\rm retained\ there}}\|M_i P_\partial M_k^*\|_{\rm HS}^2
   &\le C\,\operatorname{tr}(M_i P_\partial M_i^*)\\
   &\le C\,\operatorname{tr}(M_i(P-Q_{\rm pack})M_i^*) .
 \end{aligned}
$$
For the first line use $\sum_k M_k^*M_k\preceq C I$ by finite stencil overlap. In the second line all other box projections of this packing vanish on the local rows, which use fillings in the stencil cube. Translation averaging the last bound, dropping the retention indicator by positivity, costs $O(J^{-1}+J/n)$ by the [packing rank estimate](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition) and bounded stencil size. This proves (3). It avoids any uniform continuity assumption on the original tests under a small random shift of a Gaussian input.

## 5. The conditional limit for small coefficients

First take $\max_i|w_i|\to0$. For a fixed $J$ choose a translation controlling the sum of the two nonnegative errors from §4 by its average. Freeze also the interiors with no retained mark. This does not change the conditional law of the retained sum. The enlarged frozen data contain $\mathcal E$ eventually. For box $j$ let $u_j$ be the sum of $w_i^2$ over its retained marks. Its conditionally centered contribution is bounded by $C_J\sqrt{u_j}$. The conditional contributions are independent, $\sum_j u_j\le1$ and $\max_j u_j\to0$.

The conditional variance $V_*$ of $Y_*$ is the sum of functions of the respective walls, each bounded by $C_J u_j$. At fixed $J$ two bounded functions of wall data at diverging distances have covariance tending uniformly to zero. Indeed one wall is a fixed finite set of raw links. Apply [the direct sparse estimate (2)](WILSON_SPARSE_LINKS.md#1-estimate) with a growing length smaller than one quarter of the separation. In the variance sum for $V_*$, pairs at distance at most a fixed $K$ cost at most $C_{J,K}\max_j u_j$. Send $n$ and then $K$ to infinity. This proves $\operatorname{Var}(V_*)\to0$ at fixed $J$.

At fixed frequency $t$, Taylor expansion of each conditionally centered characteristic function about zero, followed by telescoping the products against normals of the matching conditional variances, gives error at most
$$
                C_{J,t}\sum_j u_j^{3/2}\le C_{J,t}\sqrt{\max_j u_j}.
$$
The characteristic functions are bounded by one. The conditional mean costs at most $|t|\,\mathbb E|\mathbb E[Y_*\mid\mathcal B]|$ in expectation. The difference between $\mathbb E V_*$ and $\operatorname{Var}Y$ tends to zero in the successive limits by total variance, (3) and the discarded mean square bound. Restoring the discarded sum and passing to $\mathcal E$ by conditional Jensen gives
$$
     \mathbb E\left|\mathbb E[e^{itY}\mid\mathcal E]
                  -e^{-t^2\operatorname{Var}Y/2}\right|\to0 .
$$
No division by the variance occurred. For finitely many sums use arbitrary fixed linear combinations, scaling the coefficient norm by a fixed constant.

For clarity, this gives the expected bounded Lipschitz assertion. By the uniform second moment bound, the expected conditional tail outside a large compact cube and the comparison normal tail there are uniformly small. On the cube the unit bounded Lipschitz class has finite uniform nets. Extend the net functions to continuous periodic functions of sup norm at most one on a larger cube, for example by clamping and multiplying by a cutoff. Approximate that finite list by trigonometric polynomials with uniformly bounded global sup norm using Fejér averages. Use the finitely many characteristic functions, then let the net error and the tail bound tend to zero.

## 6. Large coefficients and integer counts

For a fixed vector of sums order sites by decreasing Euclidean size $a_i$ of the coefficient vector at each mark. Its squared sum is bounded. Pad by zeros. Choose $K_n\to\infty$ as slowly as necessary so that links within $K_n$ ticks of any used mark are disjoint from the exterior, and the [sparse estimate](WILSON_SPARSE_LINKS.md#1-estimate) applies with vanishing error to the union of the first $K_n$ stencils against $\mathcal E$. This is possible since the link count is $O(K_n)$ and the cost $P_S$ there is at most $O(K_n^3)$ for this union. There is an integer $k$ between $\sqrt{K_n}$ and $K_n$ with
$$
                    k a_{k+1}^2=O(1/\log K_n).
$$
Otherwise summing the lower bounds on $a_{k+1}^2$ contradicts their squared sum bound, by the harmonic series. Keep the first $k$ marks. Drop the other marks within $(\log K_n)^{1/8}$ ticks of these. The lost squared coefficient mass is $O(k a_{k+1}^2(\log K_n)^{1/2})=o(1)$. Equation (2) makes the lost contribution negligible in mean square.

Apply §5 to the remaining tail with the exterior enlarged by the first $k$ stencils. The tail law is close in expected bounded Lipschitz distance to its deterministic normal comparison even after this enlargement. Adding the value of the first $k$ terms preserves the test bounds. Their own law decouples from $\mathcal E$ in expected variation by the choice of $K_n$. Thus the conditional and unconditional sums are both close to convolution of the unconditional head law with the same normal. This proves (1).

For $m\to\infty$ distinct faces with signs and thresholds in a fixed positive compact interval, $Y=(N-\mathbb EN)/\sqrt m$ has small coefficients. [Conditional fair bits and rounding](WILSON_THRESHOLD_INSERTION.md#11-the-whole-signed-count) give the stronger integer-law comparison, including tests with arbitrarily many jumps. Section 5 gives another proof of the normalized weak approximation using only §§1–10 of that note. An arbitrary bounded local reading need not have such a smoothing mechanism. The result also leaves open energy signals read by growing loops, increasingly many independent summaries, or functions with unbounded amplification.

## 7. Joint histograms and overlapping counts

Let $S_1,\ldots,S_h$ be a **fixed number of integer counts**. Allow arbitrary signed or unsigned sums of face threshold indicators with coefficients bounded in absolute value by a fixed integer. At a face there can be a bounded list of thresholds in a fixed compact subinterval of $(0,\infty)$. Require different thresholds at that same face to be separated by a fixed positive amount, merging identical thresholds. Thresholds on different faces need no separation. A count can use any subset of the readings, including readings also used in other counts. This includes every bin of a fixed finite histogram of the scaled plaquette costs, on any fixed number of possibly overlapping sets. Then
$$
 \boxed{\displaystyle
       \mathbb E\|\mathcal L((S_a)_a\mid\mathcal E)
                        -\mathcal L((S_a)_a)\|_{\rm TV}\to0 .}      \tag{4}
$$
Consequently **any uniformly bounded function of the whole histogram** has vanishing absolute weight on $E\le\theta_n$ under the slab and threshold conditions of §1, after centering.

Group the individual face-threshold pairs by their nonzero integer coefficient vector in the counts. There are a bounded number of groups. It is enough to prove (4) for the vector of unsigned group totals $N_j$, since the specified counts are a fixed linear map of that vector. On a subsequence suppose each group size $m_j$ is bounded or tends to infinity. Denote the vector of bounded group totals by $H$, and all remaining group indices by $I$. If $I$ is empty the [sparse bound](WILSON_SPARSE_LINKS.md#1-estimate) suffices.

For $j\in I$ put $Y_j=(N_j-\mathbb EN_j)/\sqrt{m_j}$. Their conditional law given $(\mathcal E,H)$ approaches the centered multivariate normal with **unconditional** covariance matrix $\Sigma=\operatorname{Cov}((Y_j)_{j\in I})$ in expected bounded Lipschitz distance. To see this drop terms at distance at most $K$ from the bounded groups, taking $K\to\infty$ sufficiently slowly that $K^4=o(\min_{j\in I}m_j)$. Their squared coefficient cost tends to zero and (2) controls the second moment of the loss. The remaining variables satisfy §5 with an exterior including $H$. The covariance change tends to zero and the normal laws vary continuously on this bounded set of matrices, including singular matrices.

Each $j\in I$ separately admits a positive fraction of independent fair-bit replacements with all *other* group totals, including $H$, held fixed, except on a set of probability $o(1)$. Indeed the [one-edge argument](WILSON_GROWING_TESTS.md#2-randomizing-one-bit-while-fixing-its-neighbors) now has a bounded list of spheres at each of its six centers. Other spheres with the same center as the target are concentric with distinct radii. The other centers stay distinct on the geometric event there. Thus one can still cross just the one target sphere, with uniform strict margins by compactness. Choose a positive fraction of well-separated targets for this group by bounded multiplicity and greedy packing. Availability and thinning are as in the single-count proof. The replacements need not be carried out simultaneously for different groups.

Conditioning on the auxiliary mixture in turn for each coordinate shows that $\Sigma$ dominates $c I$ as a quadratic form. Indeed for any unit direction choose a coordinate of maximal absolute coefficient and use the variance of its surviving fair bits. The same mixtures bound the expected variation cost of translating the large totals by an integer vector $v$ at fixed $(\mathcal E,H)$ by
$$
                    C\sum_{j\in I}|v_j|/\sqrt{m_j}+o(1).
$$
Use unimodality of a translated binomial and telescope the coordinates. The rounded normal comparison, obtained by shifting and scaling the normal of covariance $\Sigma$ back to count units then rounding each coordinate, has the same bound by the $L^1$ derivative of a nondegenerate normal density.

Finally average any bounded test on the integer grid over a rectangular window of lengths $\lfloor\epsilon\sqrt{m_j}\rfloor$. For the actual law and the rounded normal this costs $O(\epsilon)+o(1)$ in expected variation. The averaged test on the normalized grid has a multilinear extension with Lipschitz constant $C/\epsilon$, so the comparison from §5 applies. Rounding costs $o(1)$ for this extension at fixed $\epsilon$. Taking the upper limit and sending $\epsilon\downarrow0$ gives conditional variation convergence to the same rounded normal law irrespective of $(\mathcal E,H)$. The bounded groups themselves decouple from $\mathcal E$ by the sparse bound. Combine the two comparisons and average to recover the marginal. This proves (4) along the selected subsequence and hence for the original sequence.

This statement allows arbitrary multiplicities subject to the fixed coefficient bound after merging. It does not supply a bound when the number of reported bins diverges or distinct thresholds on one face approach one another.

The [finite checks](scripts/wilson_stencil_sums.py) compute the wall and interior projections on two small open boxes and test variation under integer shifts of overlapping totals. An arbitrary unit shift of the reported vector can leave its support entirely. This is why the smoothing argument works before the final integer map.
