# Finite measurements of a blocked field retain its long-distance correlations

24 December 2026 AST · Conditional proof for review · [Rare events](WILSON_SYM27_DEFECT_SHEETS.md) · [Reverse sampling](WILSON_SYM27_REVERSE_TV.md) · [Application](WILSON_SYM27_FINITE_TEST.md)

## 1. Statement

Use the exact marked representation with the assumptions of [the extended flow](WILSON_SYM27_EXACT_FLOW.md), including its stationary and response estimates, and the normalized forward history of [the local test](WILSON_SYM27_QUIET_TEST.md). Use the four-dimensional periodic $SU(2)$ Wilson law. As in [the surface argument](WILSON_SYM27_DEFECT_SHEETS.md), $b_k$ stays in a fixed compact interval of sufficiently large parameters, all run conditions hold through $k$, and we set $i=k-h$, $h$ sufficiently large, $k\ge h$. Thus $b=b_i\asymp 1+h$. Use the stated divisibilities at $k$, with arbitrary large enough periods. All distances in this note use the level-$i$ graph and the maximum norm. Denote the extended state there by $X$ and just its physical links by $V$.

There is a channel, independent per positive link given $V$, with at most $C b^{3/2}$ outcomes per link. Every emission probability is a polynomial of degree at most $C\sqrt b$ in the four quaternion coordinates. It reads **no marks or records**. Write $O_R$ for the emissions at the cells of $R$. For $A\subset R$ we claim
$$
 {\bf E}\left\| {\cal L}(X_A,X_{R^c}\mid O_R)
    -{\cal L}(X_A\mid O_R)\otimes{\cal L}(X_{R^c}\mid O_R)\right\|_{\rm TV}
       \le C |A|e^{-c\,d(A,R^c)} .                                   \tag{1}
$$
Use the supremum over events convention. Here $h$ is held fixed. For bounds uniform in large $h$, replace the distance in (1) by $(d(A,R^c)-C'\log b)_+$. Equation (1) concerns the expectation in the actual law of the emissions. Rare observations can change the conditional law substantially.

The proof below works also with deterministic bins of diameter at most $\eta/\sqrt b$, for $\eta>0$ sufficiently small. The polynomial channel will allow a reduction to finitely many moments of physical links.

## 2. The channel

Take $p\ge2$ an integer, $\ell=\lceil M\sqrt b\rceil$ and
$$
 D_\ell(\theta)=1+2\sum_{j=1}^{\ell}\cos(j\theta)
       =\frac{\sin((\ell+1/2)\theta)}{\sin(\theta/2)}.
$$
Given $v\in S^3$, draw $w$ with Haar density proportional to $D_\ell(\arccos(v\cdot w))^{2p}$. The denominator is independent of $v$. Return the index of a cell of diameter $\le1/\ell$ containing $w$ in a fixed Borel partition. One can take Voronoi cells at a maximal $(2\ell)^{-1}$-separated net, using a fixed ordering for ties. Disjoint balls of quarter that mesh order give $O(\ell^3)$ cells by the radial volume formula. Decode to the net point $\tilde v$. Integration over a fixed cell gives a nonnegative polynomial of degree $\le 2p\ell$ by the cosine recurrence.

On $0\le\theta\le1/(4\ell)$ one has $D_\ell\ge c\ell$. Everywhere $|D_\ell|\le C\min(\ell,\theta^{-1})$. The Haar radial element is $(2/\pi)\sin^2\theta\,d\theta$, so the normalization is at least $c_p\ell^{2p-3}$. Integration from $u/2$ to $\pi$ for $u>2/\ell$, with the trivial estimate below, gives
$$
          \Pr\{ |v-\tilde v|>u\mid v\}\le C_p(1+\ell u)^{3-2p}.        \tag{2}
$$
Only the constants $p,M$ will be increased. They have no dependence on the number of levels or on the four periods.

## 3. Two copies with the same observations

Given $O_R$, draw two independent copies $X^1,X^2$ from the posterior. After averaging over $O_R$, each copy with $O_R$ has its original joint distribution. Keep the exterior $R^c$ in a single block, including a fixed collar for the local test. A switch exchanges all variables of the two copies on a union of blocks. Each cell carries its four positive links, its marks and its readings of the complete records. We describe constraints and random ties which will be unchanged under every allowed switch.

**Records.** At every cell in the union of the two sets of occupied footprints tie a ball of radius $C_1 b$. Tying a set means all its cells must be exchanged together or left together. Choose $C_1$ to cover the connection steps, data collars and exclusion distances in [§4 of the extended flow](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods), and the contact radii in [the main measure (4)](WILSON_SYM27_MARKED_FLOW.md#2-inductive-data). Thus each entire label and its data move together, including every nested reading. Compatibility, single-label kernels, local mark decisions inside the labels and the optional factors are preserved in the product of the two weights. A new exclusion or a new optional contact would also have to be inside a tied neighborhood and hence already present in that copy before exchange or in its partner. The footprint union is invariant. This includes arbitrary grades with no small-diameter assumption on an individual label.

**Exterior constraint on the links.** In [the definition (5) of $I_i$](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites), consider each location $z$ of a $Q_i(z,V)>\tau$ test. Call it risky if some assignment of the two link sets by independent cell exchanges in its stencil gives $Q_i(z)>\tau$. Tie a fixed-radius ball about each risky location sufficient for the entire test, all the possible witnesses there and all marks which could cover those witnesses. No other test location can supply a violation of $I_i$ after any switch. The definition using all exchanges is invariant under further exchanges.

We bound these ties by events in the **single-copy** laws. If the stencil is inside $R$, large enough $b$ ensures
$$
 \begin{split}
 z\ \text{risky}\ \Longrightarrow\quad&
 Q_i(z,V^1)>(1-\epsilon)\tau\\
 &\text{or some link in the stencil in either copy has }
              |v-\tilde v|>\eta b^{-1/2}.
 \end{split}                                                         \tag{3}
$$
Indeed in the absence of the errors, every recombination is within $2\eta/\sqrt b$ of the first field in sup chord, and $Q_i$ is uniformly Lipschitz. The first event in (3) requires a center of $\Gamma_{i+1}$ or a designated displacement at the next step within fixed distance of the projected stencil. This follows by contraposition of [the quiet implication (3)](WILSON_SYM27_QUIET_TEST.md#2-a-test-using-finitely-many-virtual-refinements), using $I_{i+1}=1$, the finite center and the support of $\chi$ on nondesignated links. The test is gauge invariant, so the tree convention for the displacement is allowed. We use this implication only to estimate probabilities, by extending the first copy to the next level with its actual conditional history. That extension is not a variable being switched. Locations reading the unobserved exterior instead are covered by the fixed boundary collar.

For later counting take $L\asymp b$ as in [§4 of the surface argument](WILSON_SYM27_DEFECT_SHEETS.md#4-reflecting-at-the-original-spacing). Group record ties and the first alternative of (3) by tiles of side $L$. For a prescribed list of $n$ distinct such tiles, the probability all are needed is bounded by
$$
                                e^{-c_0 b n}.                        \tag{4}
$$
For records use (5) there for a single copy, extracting a fixed separated fraction by packing. For the first alternative of (3) use (3) there at $i+1$, with a fixed enlargement and packing in projected coordinates. Both $1+h$ and $h$ exceed the lower thresholds. Among the three possible causes one is present on at least a third of the list. Summing over sublists loses at most $3\cdot 2^n$, absorbed for large $b$. This uses no independence of the copies after averaging over the emissions.


## 4. Ties from the action

We record the precise estimates needed on the remaining part of the log weight. Signs of log terms will be included in their values. Additive constants are immaterial.

* Write the ordinary $b\mathcal B_i+D_i^{\rm ext}$ as a sum over sites and integer radii $s\ge1$, supported on balls of radius $C_2 s$ at their sites. A term has supremum $\le C b e^{-a s}$. On assignments with no marks in that ball the term is a function of the links alone with the **sum** of suprema of its second derivatives bounded by $C b e^{-a s}$, using left link derivatives. Constants permit a fixed minimum stencil.
* All the other terms, including $f^\#,g^\#$ and $U_i^{\rm err}$, can be put on fixed supports $J$ with envelopes $m_J$ such that for some $\rho>0$,
$$
                    \sup_x\sum_{J\ni x}e^{\rho\,{\rm diam} J}m_J=o_b(1).
                                                                        \tag{5}
$$
The supremum includes every background allowed in the representation. Indices can be repeated.

For the first item, take successive cutoffs in the charged length of the real clipped word series, including the redistributed prices of [local classical comparison, §2](WILSON_SYM27_CLASSICAL_LOCAL.md#2-local-prices-and-conventions) and [the corrections](WILSON_SYM27_FINITE_ORDER.md#1-what-is-retained). The same charged tail with derivatives is used in [the compact reference, §4](WILSON_SYM27_COMPACT_REFERENCE.md#4-a-reference-with-a-specified-output-mask). Fixed orders of differentiation cost a polynomial in the length and the insertion count, absorbed by the spare length exponent and face radius. Take the distance taper of [the blended action (8)](WILSON_SYM27_BLENDED.md#3-the-action-and-the-change-of-clearing-test) as zero for $\rho_\Gamma$ if no mark has been found through the cutoff. Its increments are bounded by $C e^{-a s}$. The neighbor and masked prices have fixed stencils, and in a mark-free reading the entire expression reduces to the clipped ordinary terms. Product differences give the stated estimates. No derivative of a mark decision is used.

For $f^\#$, telescope the largest allowed clamping radius as in [the extension on rough links](WILSON_SYM27_EXACT_STEP.md#4-a-choice-of-extension-on-rough-links). An increment has value bounded by the smaller of $C e^{-a s}$ at cutoff $s$ and $C_P b^{1-P}$ by [the compact remainder (5)](WILSON_SYM27_COMPACT_REFERENCE.md#3-the-compact-regular-recursion). The geometric mean suffices for (5), including the polynomial number of incident balls. The $g^\#$ terms are exponentially small in $b$ with radii $\le C b$. For the extended error use the [allocated norm (1)](WILSON_SYM27_RECTANGLES.md#1-norm-and-statement) and [the representation (2)](WILSON_SYM27_EXACT_FLOW.md#1-statement). Its bound is $e^{-D x_i}$ with $x_i=b+O(1)$ and $\lambda H=D$. Thus one can remove $|J|^{-1}$ and keep half the exponential in capped diameter while retaining $O(e^{-D b/3})$, by $|J|\le C(1+d_J)^4$. The capped diameter dominates a fixed multiple of ordinary diameter. These estimates prove (5) without imposing continuity on the record variables.

Choose $S=\lceil C_3\log b\rceil$ with $C_3$ sufficiently large. Put all ordinary terms with $s>S$ into (5), decreasing $\rho$ if necessary. Indeed their weighted incident total is bounded by $C b\sum_{s>S}(1+s)^4 e^{-a s/2}$. Enlarge the exterior block to contain the entire $2C_2 S$ neighborhood of $R^c$ and the earlier boundary collar. Thus every ordinary term with $s\le S$ reading the exterior is preserved exactly. Terms of these radii meeting any footprint are also preserved by the record ties.

### 4.1 The exchange of close links

For the remaining short terms require the following check on every link read, in both copies,
$$
                       |v-\tilde v|\le \eta b^{-1/2}e^{a s/4}.        \tag{6}
$$
If it fails, tie the entire support. Such ties and the second alternative in (3) are covered by balls centered at individual error cells. For a cell take the **largest** $s\ge0$ at which the strict opposite of (6) holds at some link there in the given copy, using $s=0$ also for (3). Use an empty ball when there is no such index. Otherwise use radius $C_4(1+s)$. For any prescribed list of distinct cells and lower indices $s_x\ge0$ in one copy, the probability all these maxima are at least the given indices is bounded by
$$
                      \prod_x C_p'(M\eta)^{3-2p}e^{-(2p-3)a s_x/4}.
                                                                        \tag{7}
$$
This is (2) and independence given the physical field in the one-copy marginal. The choice $p$ can make the tail as steep as required, then $M$ makes the front factor small.

For a short term $u$ passing (6) without reading a footprint or the exterior, take the sum $H=u(V^1)+u(V^2)$. Its range over all cell exchanges on its support is at most
$$
                               C\eta^2 e^{-a s/2}.                     \tag{8}
$$
Indeed take at each slot the midpoint of a shortest arc between its two assigned links, with opposite tangent vectors $Y_l,-Y_l$ to the endpoints. An antipodal tie can use either such arc. One has $\sup_l |Y_l|\le C \eta b^{-1/2}e^{a s/4}$ by (6) and the arc-chord bound. Every exchange only changes some signs of the tangent vectors. Expand the two values around the simultaneous midpoints. The linear terms cancel for each choice of signs. The second-order integral remainder on each path is bounded by the summed Hessian estimate times $\sup |Y_l|^2/2$. Taking the range gives (8). The clipped functions are defined along the arcs. Admissibility is needed on the switched states, already handled in §3.

### 4.2 An exact positive splitting

For each term as in (8) put $l=\min H$ over the exchanges there, and split the pair's factor as
$$
                        e^H=e^l+(e^H-e^l).                           \tag{9}
$$
For each term in (5) use $l=-2m_J$ in the same formula, including terms meeting footprints or the exterior. Sample the second part with conditional probability $1-e^{l-H}$ independently for the different terms given the pair. When it occurs tie the entire support. The respective probabilities are bounded by the right side of (8) and $4m_J$. All short terms already required to move together can simply be left unsplit. These categories use only the footprint union, deterministic supports and unordered pairs of links with the common emissions, so they too are invariant under exchanges. One may give unused bits the constant value zero.

There is a joint domination of the random ties by independent trials with those deterministic bounds, capped at one, using the same uniform seeds. Index a trial by one chosen base on its support and surround an active support by a ball there of radius at least one and at most $1+{\rm diam} J$. The sum of the trial probabilities at each base, weighted by $e^{\rho' r}$ for their ball radii $r$, is at most
$$
                             C\eta^2+o_b(1)                           \tag{10}
$$
for some fixed $\rho'>0$, by (5), (8) and the number of short terms per base and radius. If several radii at a base occur, use just the largest. The dominating trials are independent of the two copies. They are used for estimates only. In (9) the actual bits, after integration of the seeds, give the invariant expansion. For a countable splitting the total number of active terms is almost surely finite on each torus by (10), and the log of the inactive product converges absolutely apart from the finitely many core terms.

## 5. Estimating chains of ties

Consider the actual partition into connected components generated by all ties, treating untied cells as singletons. We claim that the chance a component touching $A$ meets the exterior block is bounded by
$$
             C |A|\exp[-c(d(A,R^c)-C'\log b)_+].                    \tag{11}
$$
We prove this under the law averaged over observations. It suffices to use covering balls for the ties, retaining the enlarged exterior as a target. Use one ball of radius $C_5 b$ per tile in (4), the individual error balls in (7) in each copy and the dominating balls from (10). The radii and tile centers can be rounded to integers. The coverings need not be invariant under exchange.

Here are details of the summation. A simple chain of intersecting balls uses distinct indices (type and center), by deleting loops. Prescribe their radii $r\ge1$. For tiles, a list of distinct tile centers costs a factor $e^{-c_0 b}$ per center by (4). For a list of error centers in either one of the copies use (7). For the independent dominating balls use the sum of trial probabilities of the prescribed radius at each center, by the union bound and independence between centers. Across the four classes apply Hölder with exponent four, allowing empty classes. Thus the probability is bounded by the product of single-index weights $w(x,\mathrm{type},r)$ equal to fourth roots of these bounds. In particular for some $\xi>0$ we can make
$$
       \sup_x \sum_{\mathrm{type},r} (1+r)^8 e^{\xi r}w(x,\mathrm{type},r)
                             \le \delta                              \tag{12}
$$
as small as desired. For the trial weights use the radius-by-radius bound $(C\eta^2+o_b(1))e^{-\rho'r}$. For tile weights take $\xi C_5<c_0/8$ after allowing for rounding. Choose $p$ large, $\eta$ small, $M$ large and finally the lower threshold of $b$ large. The front constants in (10) and (4) do not depend on $M$ or $p$.

A first ball touching a specified cell has at most $C(1+r)^4$ possible centers. Each successor has at most $C(1+r+r')^4$ choices given the preceding center and radii. The resulting product is bounded by $C^j\prod_{l=1}^j(1+r_l)^8$ for $j$ balls. The radius-wise bounds in (12) can be taken independent of the centers by the displayed estimates. Reaching the target requires $2\sum r_l\ge d(A,R^c)-C'\log b$. Sum the positive majorant over chains, dropping distinctness only after assigning the product weights. The geometric series with ratio $C\delta<1/2$ proves (11), including the trivial case of a start in the exterior block.

## 6. Why a switch gives total variation

Given a fixed observation, the two posterior factors contain the same one-link likelihood at each recorded slot. The product of the likelihoods is unchanged by cell exchanges. The two normalizing denominators are also fixed. After adjoining the actual bits of (9), switch a union of actual components. Every nonsplit constrained factor is transported in full, including the single copy of a record on all its occupied cells. Each inactive part $e^l$ is invariant and each active part is preserved by the tie on its whole support. The underlying Haar factors are permuted, and the record kernels are carried with their link data as in §3. This argument can be made separately on each discrete pair of label families, bit choices and switching sets. The map there is a coordinate permutation to the transported summand. Zero masses need no division. The graph, the bits and the set of components meeting $A$ are unchanged, so switching all such components off the event in (11), and switching none on that event, is a measure-preserving involution at every observation of positive probability.

The exterior in copy one stays fixed, and on success its own $A$ data become those of copy two. Before the switch $(X^2_A,X^1_{R^c})$ has the conditional product law. This is a coupling at each observation with cost at most the conditional failure probability. Integrate over $O_R$ and use (11) to get (1).

The argument is conditional on the estimates specified in §1. It transfers any obstruction to rapid decorrelation to the distribution of the observable, finite-alphabet links. It does not establish that the latter distribution mixes.

