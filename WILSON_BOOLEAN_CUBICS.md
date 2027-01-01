# Cubic and higher Boolean tests of Wilson plaquettes

[Quadratic tests](WILSON_GROWING_TESTS.md) · [Exponential estimates](WILSON_EXPONENTIAL_TESTS.md) · [Sparse links](WILSON_SPARSE_LINKS.md) · [Finite checks](scripts/wilson_boolean_cubics.py) · [Record](data/wilson_boolean_cubics.json) · [Conditional boxes](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition)

At a common threshold, the distant-record conclusion for quadratic tests extends to **every fixed degree** over $\mathbb F_2$, with no limit on the number of plaquettes read. With arbitrary thresholds in a fixed compact positive interval it extends through degree five. Degree six exhibits a sharp obstruction to using formal rank to prove fairness.

## 1. Statement

Use the ordinary periodic $SU(2)$ Wilson four-cube with Haar probability, weight $\exp(-\sum_f X_f)$, $b\to\infty$, $n\ge b$, and one orientation of each elementary face. For a deterministic set $S$ of faces write
$$
 X_f=b(1-\tfrac12\operatorname{Tr}U_f),\qquad
 B_f=\mathbf1_{\{X_f\le t_f\}},\qquad
 0<t_-\le t_f\le t_+<\infty .
$$
Let $\mathcal E$ record the links at quotient distance at least $d_n\to\infty$ from $S$, in ticks. Let $D$ be fixed and let $q$ be any multilinear polynomial over $\mathbb F_2$ on the $S$ coordinates of degree at most $D$. Use any of the following threshold conditions.

* $D\le5$, with no further condition.
* $D\le6$ and $t_+<25t_-$.
* Any $D$, with $t_{ij}(x)=u_{ij}(x_i,x_j)$ on the tested faces of type $ij$ based at $x$. This includes common thresholds. A sufficiently small uniform perturbation of such an assignment is allowed, depending only on $D,t_-,t_+$, with the unperturbed values in the same interval.

Uniformly over these choices,
$$
 \mathbb E\left\|\mathcal L(q(B)\mid\mathcal E)
                        -\mathcal L(q(B))\right\|_{\rm TV}\longrightarrow0.       \tag{1}
$$
Variation here uses tests bounded by one. Every nonconstant polynomial has variance bounded below uniformly at large $n$. For a fixed degree $d\ge2$, let $T$ be the order-$d$ coefficient tensor whose entry on distinct indices is the coefficient of their product, with zero on repetitions. If $\operatorname{pr}(T)\to\infty$ for queries of degree at most $d\le D$, the conditional law even tends to the fair bit. Here $\operatorname{pr}$ denotes partition rank over $\mathbb F_2$. For degree one use diverging support.

The entire transcript of a deterministic adaptive tree of such queries with common threshold assignment and bounded or tight depth satisfies (1). Under an analytic rank condition on the query sums, §9 allows depth proportional to $|S|$. The [slab argument in §7 of the quadratic note](WILSON_GROWING_TESTS.md#7-spectral-scope) therefore applies, including vanishing of the low-energy variance fraction for a nonconstant single query. [The fixed-gap bounds](WILSON_EXPONENTIAL_TESTS.md#5-higher-degree-queries) are exponential in $m$ for the rank-conditioned trees and stretched exponential in partition rank for one high-degree query. The convergence proof here uses an exterior separated in ticks. It gives neither an estimate for unrestricted Boolean functions nor a physical mass gap.

## 2. A conditional distribution with several independent fair bits

Fix a finite box of lattice vertices with sides of length at least ten. Its core faces have every vertex at least two ticks from the boundary. Choose at most $D$ distinct core targets in $S$. Freeze the boundary and all links outside the box, leaving the links with a strictly interior endpoint free. The variable bits are those on faces incident on a free link. Extend the thresholds arbitrarily in the allowed interval to any other faces when needed.

For each $\eta>0$ there is a $\rho>0$, uniform for any fixed finite list of box sizes, with the following property at large $n$. Except on a set of frozen records of probability at most $\eta$, the conditional distribution of the variable bits contains a component of mass $\rho$ on which all target bits are independent fair bits and every other variable bit is fixed. The choice of component is measurable in the frozen links. Boxes with disjoint interiors in a rectangular packing can use their components independently given the frozen links.

Here is the conditional measure argument. Use the boundary tree and rooted forest of [Dirichlet variance, §§2–3](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition). The boundary transport estimate there and the [direct mean estimate](WILSON_MEAN_DIRECT.md) imply that, except with probability at most $\eta$, every gauged boundary link is $\exp(H_e/\sqrt b)$ with $|H_e|\le C_\eta$. Indeed $\mathbb E X_f=O(1)$ by translation invariance and nonnegativity, and each chord of a fixed boundary loop is bounded by a fixed sum of face chords $\sqrt{2X_f/b}$. The boundary event is measurable in the frozen record. The argument bounding its probability uses the actual unconditioned law.

Gauging the interior forest to identity leaves $r$ free links with product Haar reference measure. In the coordinates $\exp(Y_e/\sqrt b)$ on these links,
$$
                X_f=\tfrac12 |(dA)_f|^2+o(1),                          \tag{2}
$$
uniformly for bounded $Y,H$. Here $A$ has values $H$ on the boundary, zero on the forest and $Y$ on the other links, and $d$ is the real lattice curl in three colors. All computations of attainable curls may use arbitrary values on interior links before setting the forest to zero by a gradient vanishing at boundary vertices. This preserves the curls and their variation space.

The conditional normalizer, using the sum of prices of all box faces, is at most $C b^{-3r/2}$. Indeed the unscaled action has a positive definite Hessian at the flat minimum for identity boundary and a uniform gap outside a fixed chart, as in [the same box proof](WILSON_DIRICHLET_VARIANCE.md#3-the-dirichlet-curl-and-a-moving-minimum). Near the moving minimum the quadratic lower bound gives the claimed integral, since the action is nonnegative. Conversely any fixed-radius ball in bounded $Y$ coordinates has mass at least $c b^{-3r/2}$ before normalization, by (2) and the Haar Jacobian.

It therefore suffices to make the limiting target prices in (2) equal to their thresholds with surjective derivative, while all other variable prices avoid their thresholds. Small open balls realize the $2^k$ target patterns for $k$ targets with all other bits identical. Strict inequalities on smaller closed balls persist in neighborhoods of the boundary and threshold data. Finite subcovers of these compact parameter sets and the finite target choices give uniform margins and masses. Subtract equal masses $\rho/2^k$ from the first eligible list of atoms in a fixed ordering. This defines the required conditional mixture. Conditional independence follows because no face uses free links of two boxes.

## 3. Simultaneous crossings of the thresholds

The target curls involve only interior links. Any other variable face with an interior edge outside the union of the target edges has a free real curl variation with all target curls fixed, before forest gauge. Thus its threshold equality has empty interior in the affine space of remaining link variables. A variable face meeting the outer boundary has such an edge, since the targets are in the core. We analyze the other faces using the full signed incidence rows of their boundaries.

### Arbitrary fixed degree with thresholds varying in the face plane

Choose six unit vectors $v_{ij}\in\mathbb R^3$ such that any three are linearly independent, for instance normalized vectors $(1,s,s^2)$ for distinct $s$. Extend the prescribed arrays $u_{ij}$ to the whole box. Set the desired curls on the core to
$$
                 F_{ij}(x)=\sqrt{2u_{ij}(x_i,x_j)}\,v_{ij}.
$$
These curls are attained. For $i<j$ add to the $j$-link field the sum of $F_{ij}(a,x_j)$ over the first coordinate $a$ from the lower box endpoint in direction $i$ to $x_i-1$. This contributes precisely the chosen $ij$ curl and zero in the other planes. Use these values on all interior links, leaving the actual boundary data unchanged.

The derivative of **all** core prices at this point is onto. A linear dependence gives, at each edge in direction $i$, a signed sum of adjacent differences of the weighted vectors $c_f F_f$, with coefficients extended by zero off the core. The three possible vector directions are independent. The scalar weights $c_f\sqrt{2u_f}$ must therefore agree on neighboring parallel faces across each such edge. These equalities hold also at the edge of the core against a zero coefficient. Finite support in each plane forces every coefficient to vanish.

A variable face outside the core has an interior link outside every core face. Indeed it has a strictly interior vertex, and either it has a vertex on the boundary or it has a vertex only one tick from it. In the boundary case use an edge from a strictly interior vertex towards the boundary. In the other case use an edge at a vertex one tick from the boundary. Vary the unused links to avoid all these finitely many equalities, then use surjectivity to keep the target prices at threshold and move all other core prices slightly off threshold. This supplies the point needed in §2. The strict balls and compactness argument there also allow small changes to the target thresholds. To see that the allowed perturbation can be chosen independently of $\eta$, first use only the core map on its interior links. The submersion and a finite subcover over the compact unperturbed arrays give a uniform positive radius of admissible changes with surjectivity retained. This map involves no boundary data. Avoid the outer equalities afterwards as above.

### Up to five targets, and the sixth

Every set of at most five distinct elementary face boundaries is linearly independent. In a minimal dependence every edge of every involved face must be shared. Two different squares share at most one edge, so a face needs four distinct neighbors. In the five-face case all pairs must share an edge. But the two neighbors across opposite edges of a given face cannot share an edge. Their coordinate ranges perpendicular to those edges within the given plane are disjoint.

For independent target rows the prescribed target curls may be chosen freely on the product of spheres of radii $\sqrt{2t_f}$. The price derivative is onto because every radius is positive. Any other full row in their span is a combination with at least two nonzero coefficients. The squared length of that combination is nonconstant on the product of spheres, by varying one vector while the sum of the others is nonzero. Its equality to a threshold has empty interior by real analyticity. Avoid all such equalities, and then avoid the remaining ones along the affine fiber of the target curls. This covers independent targets of any cardinality.

If six targets are dependent, the dependence is unique up to scale and uses all six. Each face has at least three edges shared with exactly one other face, since only five neighbors are available. The graph on six faces of these two-face shares has minimum degree three and is connected. All coefficients in the relation thus have equal absolute value. No edge can be shared by three faces, since three signs cannot sum to zero. After rescaling and changing the signs of the curls the sole constraint is that the six vectors sum to zero.

Under $t_+<25t_-$ the largest length is strictly less than the sum of the other five. There exist noncollinear vectors of those lengths with sum zero. Indeed the achievable lengths of a sum of segments of lengths $a_i$ form the interval $[\max(0,2\max a_i-\sum a_i),\sum a_i]$, by adding one segment at a time and varying its angle. For the five smaller lengths the largest sixth length lies strictly inside this interval. One can achieve it by a nondegenerate final triangle, since the possible previous resultant lengths then intersect the open triangle interval. The price derivative on the sum-zero space is onto. A dependence would require scalar multiples of all six vectors to equal the same vector, impossible for noncollinear nonzero vectors unless every multiplier vanishes.

No seventh full face row lies in their span. Otherwise use any five as a basis to obtain another six-face relation involving the seventh, with all coefficients again of equal magnitude. Reducing the two signed unit relations modulo two and adding would identify the edge sets of two distinct faces. All nontarget equalities can thus be avoided on the remaining fiber. This completes §2 in the stated cases.

## 4. Rank facts and loss from the frozen boundary

For an order-$d$ tensor $T$ with $d\ge2$, partition rank $\operatorname{pr}(T)$ is the least number of summands, each a product across a nontrivial bipartition of the slots. The bipartitions may differ between summands. Regard $T$ as a multilinear form over $\mathbb F_2$ and define
$$
 \operatorname{bias}(T)=\mathbb E_{x_1,\ldots,x_d}(-1)^{T(x_1,\ldots,x_d)},
 \qquad \operatorname{ar}(T)=-\log_2\operatorname{bias}(T)
$$
using independent uniform vector arguments. Averaging the first argument gives the probability that its coefficient vanishes. Thus $\operatorname{ar}(T)\le\operatorname{pr}(T)$. Indeed in each product require the factor omitting slot one to vanish. Expose the remaining slots in order. Enforce each constraint when its last variable is exposed, at cost at most one binary homogeneous equation per constraint. The reverse implication for boundedness follows from [Milićević, Theorem 3](https://arxiv.org/pdf/1902.09830). For fixed order, diverging partition rank therefore implies vanishing bias.

Two more rank results are useful.

1. [Briët and Castro-Silva, Theorem 1.4 and §2](https://arxiv.org/pdf/2212.13728) imply that diverging partition rank remains divergent in probability after retaining each coordinate independently with any fixed positive probability. This holds both for the same retained set in all slots and for independent sets in the separate slots. It also holds if the retained sets contain such a selection, by restriction monotonicity.
2. By [Draisma and Karam, Theorem 1.1](https://arxiv.org/pdf/2303.03485), along any sequence of diverging partition rank we can choose $r\to\infty$ sufficiently slowly and restrict all slots to a common set of size at most $C_d r^{C_d}$ retaining rank at least $r$. Take the union of the slot sets supplied by the theorem. One may first pad by zeros and then discard all padded coordinates.

We need to handle dependent bad boundaries *before* the independent thinning. Let a random subset $A$ of the coordinates omit each coordinate with probability at most $\eta$, without any independence assumption. For every $\delta>0$ one can choose $\eta=\eta(d,\delta)>0$ so that along any sequence of diverging partition rank,
$$
       \limsup_n\Pr\{\operatorname{pr}(T|_{A^d})\le R\}\le\delta
                        \qquad\text{for each fixed }R.             \tag{3}
$$
Suppose the probability exceeds $\delta$ on a subsequence. Take the polynomial-size restriction in item 2. Sample $K=\lfloor(\log_2 r)/2\rfloor$ independent copies of $A$ **conditioned on the low rank event**. Each ordered $d$-tuple is missed by all the copies with probability at most $(d\eta/\delta)^K$. Choose $\eta$ small enough that multiplying this bound by $(C_d r^{C_d})^d$ gives $o(1)$. Hence some $K$ sets cover every tuple by their principal powers. Inclusion–exclusion on these powers writes the restricted tensor as a sum of at most $2^K-1$ tensors, each obtained by restricting one low rank tensor to an intersection and extending by zero. These operations cannot increase partition rank. This would give rank at most $\sqrt r R<r$. The argument also works in characteristic two, with the inclusion–exclusion identity read in that field.

## 5. Restricting to at most $d$ targets per box

Here we prove that a diverging rank tensor has a restriction still of diverging rank on a union of cores with at most $d$ tested coordinates per box. The assertion applies to **all tensors**, including those with nonzero repeated-index entries.

In each cyclic coordinate partition into intervals of lengths $L$ or $L+1$, with $L=16(4D+1)$ fixed and $n$ sufficiently large. Shift all cuts in all four coordinates by $8j$ for $j=0,\ldots,4D$. For a given base coordinate and axis, at most one shift brings a cut within two ticks. Thus any $d\le D$ faces are jointly in cores for some shift. By the inclusion–exclusion argument of §4, at least one of these constant-many principal restrictions retains diverging rank, choosing a largest one each time.

Label the face positions injectively within each box, reusing a fixed finite label set across boxes. Split the tensor separately in each slot by position label. One of the bounded number of rectangular pieces retains diverging rank by subadditivity. The union of the $d$ chosen labels selects at most $d$ positions per box. The principal restriction to those positions contains that rectangular piece, proving the assertion. All box sizes used for (1), including in the uniform threshold perturbation in §3, depend only on $D$.

## 6. High rank gives vanishing conditional bias

Use $e(u)=\exp(2\pi i u)$ for $u\in\mathbb R/\mathbb Z$. Allow a nonclassical polynomial $P:\mathbb F_2^S\to\mathbb R/\mathbb Z$ of degree at most $d$, meaning all $(d+1)$-fold additive differences vanish. Its $d$-fold difference is independent of the base point and additive in each step, so takes values in $\{0,1/2\}$. Write it as $T/2$ for a multilinear form $T$ over $\mathbb F_2$. For $P=q/2$ this gives exactly the coefficient tensor of §1. For other phases repetitions may be nonzero. On a coordinate subcube with arbitrary fixed values off $J$, the top tensor is $T|_{J^d}$. Repeated Cauchy–Schwarz on that subcube gives
$$
       |\mathbb E_J e(P)|^{2^d}\le
       \|e(P)\|_{U^d(J)}^{2^d}
          =\operatorname{bias}(T|_{J^d}),                          \tag{4}
$$
where the expectation uses uniform bits and the norm is the Gowers norm on the free coordinates.

Assume $\operatorname{pr}(T)\to\infty$. Choose the deterministic packing and targets of §5. Freeze all links except the interior links of the boxes with targets. For large $n$ this frozen record contains $\mathcal E$, since these boxes have bounded diameter and meet $S$. Fix $\delta>0$, then $\eta$ from (3), then $\rho$ from §2. Let $A$ consist of the targets in available boxes. The mask in (3) is this mask on the selected principal restriction. Its marginal omission bounds are exactly those of §2.

On a frozen record independently draw the mixture choices on available boxes. The union $J$ of targets in selected fair components contains, by coupling, an independent per-coordinate retention on $A$ with some probability $p>0$. Indeed use independent proposals of probability $p$ per target, with $1-(1-p)^D\le\rho$. Take the whole box whenever there is any proposal and add independent randomized acceptances on the remaining boxes to make the probability $\rho$ in each. The rank result in §4, item 1, now applies. For each fixed $K$, conditional on available rank larger than $R$, the chance of final rank at most $K$ tends uniformly to zero as $R\to\infty$. By (3),
$$
          \limsup_n \Pr\{\operatorname{pr}(T|_{J^d})\le K\}
                  \le \delta.
$$
Once all other outcomes and the component choices are fixed, the $J$ bits are independent fair bits. Apply (4) and average, passing down to $\mathcal E$ by conditional Jensen. The rank-to-bias implication in §4, followed by $K\to\infty$ and $\delta\downarrow0$, gives
$$
              \mathbb E|\mathbb E[e(P(B))\mid\mathcal E]|\to0.      \tag{5}
$$
The auxiliary choices of $\eta,\rho,p$ depend on $\delta$ and stay fixed during the rank limits. There is no requirement that a large collection of boxes all be available.

For $d=1$ the phase is a constant multiple of a parity. For diverging support choose a shift and a single position label retaining diverging support by the finite covers in §5. With $M$ targets, at most $M/2$ are unavailable except with probability at most $2\eta$ by Markov. The chance of no fair target is then at most $(1-\rho)^{M/2}$. One fair bit suffices to cancel the average. This proves (5) for diverging support by taking $\eta\downarrow0$.

## 7. Low characteristic and bounded rank

We show by induction through degree $D$ that every such phase satisfies
$$
       \mathbb E|\mathbb E[e(P(B))\mid\mathcal E]-\mathbb E e(P(B))|
                       \longrightarrow0 .                         \tag{6}
$$
Constants are immediate. Bounded-support parities follow from [the sparse link estimate (2)](WILSON_SPARSE_LINKS.md#1-estimate) on the edges of the bounded number of faces. Use its box parameter tending to infinity sufficiently slowly that $4L\le d_n$ and the direct mean hypotheses hold. Diverging support follows from (5). Passing to subsequences with bounded or diverging support suffices.

For $d\ge2$ pass similarly to bounded or diverging partition rank of $T$. Diverging rank is covered by (5). For bounded rank, $\|e(P)\|_{U^d}^{2^d}=\operatorname{bias}(T)$ is bounded below by §4. By [Tao and Ziegler, Theorem 1.20, GIP$(d-1)$](https://arxiv.org/pdf/1101.1469), $P$ is a function of a bounded number of **nonclassical** polynomials of degree at most $d-1$. After subtracting constants, each such polynomial takes values in $2^{-(d-1)}\mathbb Z/\mathbb Z$. Indeed $\Delta_h^2=-2\Delta_h$ on this binary domain, so for a degree-$k$ polynomial $Q$ we have $2^k\Delta_h Q=0$. Fourier expansion on the product of these finite cyclic groups expresses $e(P)$ as a bounded number of terms with bounded coefficients, each a phase of an integer linear combination of the lower-degree polynomials. These combinations have degree at most $d-1$. The induction hypothesis proves (6). The use of nonclassical polynomials matters already for the fourth elementary symmetric polynomial, as explained in [Tao and Ziegler, Example 1.16](https://arxiv.org/pdf/1101.1469#page=6).

For $P=q/2$ this proves (1). For a nonconstant $q$ choose a monomial of maximal degree $k$. The shifts in §5 put all its variables into cores at once. Target just these $k$ variables. At most $k$ boxes are needed, so using $\eta<1/(2D)$ they are simultaneously available with probability at least $1/2$. Conditional on the joint fair choice, any fixing of the other bits leaves the selected monomial present. Each bit outcome occurs on at least one of the $2^k$ assignments. Thus each has unconditional probability at least $\rho^D 2^{-D-1}$, proving the variance claim. The transcript statement follows by expanding each fixed-depth leaf indicator into a bounded sum of signs of polynomials of degree at most $D$, then truncating a tight depth as in [the quadratic argument, §5](WILSON_GROWING_TESTS.md#5-from-characters-to-transcripts).

## 8. A degree-six obstruction at ratio 25

Take the six faces of an elementary three-cube, label one $0$, and set $t_0=25t$ and the other five thresholds equal to $t>0$. The face loop of $0$ is the boundary of the disk formed by the other five faces. It is a product of conjugates of those face loops with suitable orientations. For instance start with the opposite square and attach the four side squares, replacing a common boundary path by its complement in each square. Internal paths cancel. The chord $|1-U|$ is invariant under conjugation and inversion and subadditive under multiplication. Consequently
$$
                       \sqrt{X_0}\le \sum_{i=1}^5\sqrt{X_i}.
$$
Thus the formal polynomial $(1+B_0)\prod_{i=1}^5 B_i$ is identically zero on the actual bits, at every coupling. The same holds for $t_0>25t$.

Sum these polynomials modulo two on $m$ disjoint cubes. Restrict the top tensor to the six slot sets of corresponding face labels, one slot per label. This gives the order-six diagonal tensor of length $m$, of bias $(1-2^{-5})^m$ by independence of the uniform inputs in the bias definition. Its partition rank diverges by §4, and restriction cannot increase partition rank. Yet this sign has expectation one. Hence the interval condition in §1 for uniform degree-six fairness and variance cannot include ratio 25. This example leaves the distant-record estimate (1) for unrestricted thresholds in higher degree open.

## 9. Linear depth under a rank condition

Fix $0<\alpha\le1$ and $m=|S|\to\infty$. Use the hypotheses in §1, allowing the perturbation radius in its third condition to depend also on $\alpha$. For every path of a deterministic adaptive query tree require every nonempty sum of queries along that path to have one of the following properties.

* The sum is affine and has at least $\alpha m$ active coordinates.
* The sum has degree $2\le d\le D$ and its top tensor has **analytic rank** at least $\alpha m$.

Let $\pi$ be the transcript law of the same tree answered by independent fair bits. There is a $c>0$, depending only on $D,\alpha,t_-,t_+$, such that for depth at most $cm$ the actual transcript $Z$ satisfies
$$
                     \mathbb E\|\mathcal L(Z\mid\mathcal E)-\pi\|_{\rm TV}
                                      \longrightarrow0.              \tag{7}
$$
For examples with growing numbers of degree-$D$ monomials, take $N$ disjoint groups of $D\ge2$ faces, with the product of each group's bits as one input to a binary linear code. Choose query rows so every nonzero row combination has at least $N/4$ nonzero entries, as in [the quadratic example](WILSON_GROWING_TESTS.md#1-two-results). Restricting the $D$ tensor slots to corresponding positions in the groups gives the diagonal tensor on at least $N/4$ groups. Its analytic rank is at least $-(N/4)\log_2(1-2^{1-D})$.

For the proof use the properties of analytic rank in [Briët and Castro-Silva, §2 and Theorem 1.4](https://arxiv.org/pdf/2212.13728). It is subadditive, monotone under rectangular coordinate restriction, and deleting one slice costs at most one. Independent per-coordinate retention of fixed positive probability, shared between the $d$ slots, retains at least a constant fraction of rank $r$ except with probability at most $C e^{-c' r}$.

Set $\epsilon=\alpha/(4D)$. Choose one packing as in §5 with lengths $L$ or $L+1$, now with $L$ a sufficiently large constant depending on $D,\alpha$. Average over all translations. Each face is outside the cores with probability at most $C/L$, so choose a translation losing at most $\epsilon m$ faces. Freeze all links except the interiors of boxes whose cores contain a tested face. This gives one common record $\mathcal B\supset\mathcal E$ for the whole tree at sufficiently large $n$.

Call a used box bad if it violates the gauged boundary bound of §2, taken with $\eta=\epsilon/2$. In a good box the same boundary bound ensures availability for every choice of at most $D$ core targets. The number of tested core faces in bad boxes is at most $\epsilon m$ with probability tending to one. Its expectation is at most $\epsilon m/2$, and its variance is $o(m^2)$. Indeed each box has bounded weight and the bad indicator depends only on a bounded set of boundary links. For any two such sets at diverging separation their indicator covariance tends uniformly to zero by [the sparse link bound (2)](WILSON_SPARSE_LINKS.md#1-estimate). Pairs within fixed distance contribute only $O(m)$ with a distance-dependent constant. Dividing by $m^2$ and then sending the distance cutoff to infinity gives the variance claim.

On the resulting good frozen event, passing to all good core positions loses at most $2\epsilon m$ coordinates. Each top analytic rank drops by at most $2d\epsilon m$, so retains at least $\alpha m/2$. The position-label splitting in §5 and subadditivity retain rank at least $\kappa m$ on some choice of at most $d$ targets per good box, with $\kappa>0$ fixed. The same holds for affine support by selecting one position label. **The targets may depend on the query sum and the frozen record.** We are bounding separate conditional expectations given exactly the same $\mathcal B$. Each mixture is a representation of the correct conditional law for that bound.

Use the independent thinning coupling of §6, the exponential rank estimate above and (4). For every path sum $Q$ on the common good event we obtain
$$
                      |\mathbb E[(-1)^{Q(B)}\mid\mathcal B]|
                             \le C e^{-c''m}.
$$
In the affine case use the exponentially small chance of no fair active coordinate. For a leaf of depth $l$, expand its indicator as $2^{-l}$ times a product of $l$ factors $1\pm(-1)^{q_j(B)}$. Its conditional probability differs from $2^{-l}$ by at most $C e^{-c''m}$. Summing over at most $2^{cm}$ leaves gives $o(1)$ for $c$ sufficiently small. The exceptional frozen records cost at most twice their probability. Pass down to $\mathcal E$ to get (7).
