# A spatial-volume exponent for the gap through arbitrary weak-coupling refinement

24 December 2026 AST · Conditional proof for review · [Defect surfaces](WILSON_SYM27_DEFECT_SHEETS.md) · [Exact extended measure](WILSON_SYM27_EXACT_FLOW.md) · [Earlier fixed-volume estimate](WILSON_SYM27_FIXED_VOLUME.md)

## 1. Result

Let $\gamma_B(n)=-\log(\lambda_1/\lambda_0)$ be the all-sector log gap per tick of the physical periodic SU(2) Wilson transfer at bare coefficient $B$, on a spatial cube of side $n$. As in [the fixed-volume estimate](WILSON_SYM27_FIXED_VOLUME.md), use runs of $k$ dyadic steps with $b_0=B$ and $b_k$ in a fixed compact interval of sufficiently large parameters. Assume the analytic construction, exact identity with records, conditional reverse occupancy and local estimates of [the extended flow](WILSON_SYM27_EXACT_FLOW.md) and its dependencies. We use translation-covariant finite stencils in the normalized transitions as specified there. Under those hypotheses the proposed bound is
$$
       \boxed{\displaystyle
                2^k\gamma_B(2^k m)\ge e^{-C m^3}.}                 \tag{1}
$$
The constant is uniform in the number $k$ of refinements and integer $m\ge1$ in the regime of that estimate. The power in the earlier loss was $m^{12}(1+\log m)^5$. In this argument:

* The blocking stops only a **fixed** number of steps before the terminal level. A graph in time and space avoids the retained records.
* Each join can have log cost $C m^3$. Many separated joins give a comparison of the two partition functions with log cost $o(1)$ by even and odd parity.

The result concerns the original transfer through the exact integral identity. In particular there is no spectral hypothesis on a transfer of the effective action. The right side still goes to zero with spatial size. This is not a proof of a mass gap on $\mathbb R^4$.

## 2. Levels, surfaces and time windows

We first take sufficiently large $m$. Constants in the sequel are independent of $m,k$. All levels used for the extended representation satisfy its minimum period hypothesis because the periods grow like $2^{k-i}$ and $b_i=O(1+k-i)$. Eventually we take
$$
 T=\lceil\exp(D m^3)\rceil,\qquad s=2^k T,\qquad n=2^k m.
$$
Take two independent histories on the $T$-ring in terminal units. The level of the surface construction is $i=k-h$, and the switch is at level $l=i-a$, with fixed positive integers $a,h$. Write $M=2^{h+a}m$, $t=2^{h+a}T$ for its space and time periods. The case $k<h+a$ is deferred. We choose constants in the following order.

1. Fix a small unmarked margin $\epsilon_0$ as in [the earlier switch, §3](WILSON_SYM27_FIXED_VOLUME.md#3-choice-of-a-cut-and-of-the-replacement). If all faces in a fixed neighborhood have amplitude at most $2\epsilon_0$, all unmarked tests for affected sites pass. Take $u>0$ small enough for the spatial gauge construction of §4 below.
2. Choose $a$ and a small fixed displacement tolerance by [the local refinement argument](WILSON_SYM27_QUIET_SLICES.md#2-fixed-number-of-local-refinements) at target amplitude $u$. Take $w=\lceil C_w(1+h+a)\rceil$ in level-$l$ units, with $C_w$ sufficiently large compared with all the fixed data collars divided by $1+h+a$, the step bounds for footprint chains and their exclusions, and test radii. The levels from $l$ to $i$ have $b_j\asymp1+h+a$ for $h\ge a$.
3. In [the surface assertion](WILSON_SYM27_DEFECT_SHEETS.md#1-the-change-of-scale-in-the-cut-construction), choose the band coefficient $A_0$ large enough to contain the projections of the width-$20w$ switch bands and all buffers for the $a$ refinement steps. This is a constant independent of $h\ge a$. Then choose $h$ large enough for that assertion. From now on all such radii are fixed in their own units.
4. Take candidate intervals of length $O_h(m+1)$ in level-$i$ time units as in that assertion. Place them with separations at least $10m^4$ in switch units, including from the wrap, using a deterministic list of at least $c T/m^4$ intervals. A polynomial spacing longer than $m^3$ is convenient to bound the sum of all interaction tails. Constants in probability and cost bounds below are independent of $D$ for $D\ge1$. At the end choose $D$ large enough.

At each interval, the graph $f$ in level-$i$ units can be taken from a fixed catalog of size at most $\exp(Cm^3)$. Indeed its heights on the spatial grid of that construction are integers in $[1,m]$ relative to the lower layer. On a spanning tree choose one height in at most $m$ ways and the increments in at most three ways per edge. The number of vertices is $O_h(m^3)$. Choose one independent uniform proposal per interval from this catalog, independently of the histories. We will keep the same proposals in both integrals. At level $l$ use the integer height
$$
                g(x)=\lfloor 2^a f(x/2^a)\rfloor .
$$
Neighboring heights differ by at most one. Rounding is harmless for all band conditions.

## 3. Qualification from the exterior

We work toward a success probability in the **marginal** law on level $l$. A proposal qualifies if on each copy the following exterior tests pass.

* No retained footprint meets $|r-g(x)|\le 9w$.
* Let the interior vertices be $g(x)-4w<r<g(x)+4w$. Change all links with at least one endpoint in the interior. Every plaquette using only unchanged links in the exterior collar out to distance $8w$ from the graph must have amplitude at most $u$.

These tests use the common exterior of all the proposed interiors and the retained family, with no test on the links to be redrawn. They are meaningful regardless of the eventual switch. We show that with probability $1-o(1)$ at least $T e^{-C_1 m^3}$ proposals qualify if $D$ is sufficiently large.

By [the surface estimate](WILSON_SYM27_DEFECT_SHEETS.md), the expected fraction of intervals having no clear graph at level $i$ is at most $C m^3 e^{-c m}$. Markov gives at least half with a graph except with probability $o(1)$. Given the two level-$i$ states, pick a witness from the catalog at each such interval. The independent proposals agree with the witnesses at a proportion at least $\tfrac12 e^{-Cm^3}$ except with probability $o(1)$ by the Bernoulli variance bound. This use of proposals ensures that no later selection based on interior values is needed when conditioning on the exterior at level $l$.

Expose the $a$ reverse steps from $i$ to $l$. For precision one may use widths at the intermediate levels given by projecting a width-$20w$ band and adding a fixed number of collars of radii $C b_j$ at each step, including the projections of all earlier collars. The band projects to a band about the rescaled graph since neighboring spatial heights differ by at most one. All widths are $O_a(1+h+a)$ and each band has at most $C m^3$ cells. Discard a candidate in a step if a new free component in either copy touches its prescribed band. The conditional independent Bernoulli domination by (3) of the extended flow gives at least $p=\exp(-C m^3)$ probability of no dominating hit per candidate. This follows by summing the incident bounds on both copies, using $1-z\ge e^{-2z}$ for the small probabilities. A retained label at the next finer level touching the required region would project into a retained or free component meeting the checked band at the preceding step. Thus the selected bands continue to have no retained data.

The count uses no independence of misses in different windows. For $N$ current candidates the variance of the number untouched by the independent dominating trials is at most
$$
      \sum_C t_C n_C^2\le C m^3 T,
$$
where $n_C$ is the number of bands a trial can hit. Indeed use the independent resampling variance inequality or the martingale differences in the list of trials. One trial changes the count by at most $n_C$, and $n_C\le C(1+j_C)$ by the diameter bound at these fixed levels. Sum the weighted incident bound over the torus. The conditional probability of fewer than $Np/2$ survivors is at most $C m^3 T/(Np)^2$.

After the free choices are exposed require the displacements on the surviving bands to be within the fixed tolerance. As in [the straight-window count, §5](WILSON_SYM27_QUIET_SLICES.md#5-small-displacements-and-the-count), the conditional probability given all exterior vectors is at least $e^{-C m^3}$ for each candidate. These are unpinned slots. The compact potential has oscillation $O(1+b_j)$ per varied vector by its absolute Hessian rows and the gradient at zero, the inner ball of the cutoff has fixed positive volume in unscaled coordinates, and the extra tilt costs a bounded amount per incident cell. The regions are disjoint. Sequential conditioning thus dominates independent Bernoulli trials from below. Applying the same count estimate for the fixed number of stages proves the claimed count after increasing $C_1,D$.

To see that these histories actually qualify, the curvature contraction in [§2 of the straight-window argument](WILSON_SYM27_QUIET_SLICES.md#2-fixed-number-of-local-refinements) is local. At any requested final site, take a rectangular patch about its projection at level $i$ inside the clear band. Its radius $C_a(1+h+a)$ covers all backward stencils for that test. Clamp **each coordinate** to the patch on the cover, copying the tangential links and using identity on collapsed edges. Every face is copied or collapsed. The resulting amplitude bound is $\tau$ by the unmarked invariant on the patch. The exact stationary string reduces this to $<u/4$ by choice of $a$. At each of the fixed number of steps the actual center differs from the truncated center only by the prescribed small displacement, up to the restored local tree gauges. Comparison to the exact string costs at most $C_a(\zeta+e^{-c\min b_j})$ by the fixed Lipschitz bounds and the exponentially small truncation error. Here $\zeta$ is the fixed tolerance. This gives amplitude below $u$ on the required collar. No global completion on a bent domain is required.


## 4. Filling between two jagged boundaries

A success requires no retained footprint in $|r-g(x)|\le 3w$ and **both** physical links at each oriented positive slot based in $|r-g(x)|\le 2w$ within chord $\xi$ of identity. The constant $\xi>0$ is fixed sufficiently small. Only this success test will be used during switching.

On a qualifying exterior we construct a filling with a uniform margin. Put $a(x)=g(x)-4w$ and $b(x)=g(x)+4w$. At the lower boundary make a spatial connection between $(x,a(x))$ and $(y,a(y))$ for spatial neighbors, by traveling vertically to height $\min(a(x),a(y))$, using the spatial edge there and traveling to the other endpoint. Every link is exterior. Each resulting spatial plaquette is bounded by $C u$ in chord. Indeed move the four horizontal steps down to the minimum of the four heights. The vertex heights differ by at most two around the plaquette. This costs at most eight exterior temporal faces and one spatial face by bi-invariance. On the upper boundary use the maximum and move upwards.

By [the three-dimensional gauge estimate](WILSON_SYM27_FIXED_VOLUME.md#2-a-spatial-gauge-estimate-independent-of-the-period) each such spatial connection can be gauged to within $C\sqrt u$ of identity on every edge, independently of the side. The estimate applies to an ordinary spatial torus after the preceding pullback. Its proof fills the edges, faces and bricks of side comparable to $u^{-1/2}$ using extension of maps from boundaries of dimension at most two to $S^3$. Extend each boundary gauge vertically **into its exterior**, making those vertical links identity for a fixed further number of layers. Each unchanged horizontal edge within four layers of the boundary and wholly exterior is within $C\sqrt u+C'u$ of identity by the temporal strips to the corresponding boundary edge. Thus all unchanged links of any changed plaquette are controlled in these gauges. In fact such a link is at bounded distance from the boundary since the neighboring heights change by at most one. One may use ten layers throughout, with $w$ fixed large.

Use the identity gauge on the interior vertices. Prescribe every changed link to be identity in the resulting frames, allowing chord perturbations of size $\xi$. Thus the links on the central band are in the actual identity caps. For small enough $u,\xi$ every changed face has amplitude below $\epsilon_0$, and the unchanged faces in the guard remain small. Every affected unmarked decision passes by the fixed local margin. There is no need to match the two exterior gauges to one another.

Condition on the retained label identities and records and all links exterior to the proposed interiors, then on any other interiors. No record kernel involving a changed link is present at a qualified location and all optional tests there have no contact. The ordinary action change between an allowed old filling and any of the new cap fillings is at most $C m^3$ by the uniform per-site bounds and exponential tails as in [§4 of the fixed-volume proof](WILSON_SYM27_FIXED_VOLUME.md#4-conditional-cost-and-success-on-the-pair). In detail the number of slots within distance $r$ of a graph is at most $C M^3(1+r)$ by its spatial Lipschitz bound, so the exponential tails are summable with this cost. For the extended interaction the [allocated norm](WILSON_SYM27_RECTANGLES.md#1-norm-and-statement) gives the same estimate. A term of capped diameter $d$ touching the change has every site at ordinary distance at most $C(1+d)$ from the changed set. This holds even for whole axes, since their caps are a fixed fraction of the periods. Allocate its cost across the sites of its support. There is a bounded incident sum with exponential weights in $d$ at these fixed levels, so summation gives $O(M^3)$. Finally the product of the Haar cap volumes on $O(M^3)$ links costs $\exp(-C m^3)$. The conditional success probability is therefore at least $\exp(-C_2 m^3)$. The comparison is between integrals, so no distribution on an individual boundary gauge is assumed.

The successful count on the original pair of rings consequently satisfies
$$
   \Pr\{N_{\rm suc}<T e^{-C_3 m^3}\}=o(1)                          \tag{2}
$$
for a fixed $C_3$ and sufficiently large $D$. Indeed the qualified list is known under the first conditioning, and sequential exposure gives the independent lower domination. Qualification depends on no interior values for the proposals held fixed. The count (2) uses only the successful tests at level $l$ after taking the marginal, with the independent proposal randomness.


## 5. Many switches on the same pair

Use two nominal time sheets of length $t$ in both integrals. A parity $p\in\{0,1\}$ specifies the identification at the time wrap. At zero it gives two $t$-rings, at one a single $2t$-ring. A toggle at a successful graph exchanges the two copies at every base cell $(x,r)$ with $r\ge g(x)$, and changes $p$ to $1-p$. Assign all links by their base, including temporal ones. The adjacencies at the original wrap are preserved under the change of identification. Every adjacency that can change lies within two units of the graph, including spatial steps straddling the change of height. Thus all new faces in the affected band have small chord by the two identity caps. All local unmarked tests pass.

The following points justify the same operation on the **extended** variables.

* The two successful bands have no retained footprints in a width much larger than the step bound for connected footprints and all the fixed data collars. A step connecting two cells in a footprint cannot leap over the band since the graph is Lipschitz. A path may cross the old time origin, but there the coordinate change preserves the actual adjacency. Hence every footprint and its data collar can be transported as one object with all internal neighbor relations unchanged. No new contact or exclusion is created across the new adjacency. All ancestors project inside the footprint and their margins at earlier levels grow by doubling, dominating the earlier fixed data radii. More explicitly, the signed height above the lifted graph at a fine cell agrees with twice that at its parent up to a bounded rounding error at each step. Iteration bounds the loss divided by the dilation by an absolute constant. The time translation at each base cell on a transported piece lifts to twice that translation at the preceding level. Every cell tree there keeps its original within-cell coordinates.
* The proof of [matching arcs, §4](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods) now applies to these neighborhoods. For each transported label the summands defining its kernel involve finite local tests, the compact integral on its enlarged reading set with distant constants canceled, the transported earlier kernels, and numerical low-grade contact multipliers along the footprint. All these neighborhoods are transported isometrically on the local stencils. This argument does not require an upper bound on the length of the label. Nested joint records move once, with one relabeling of their coordinates. All retained kernel measures, discrete summations and optional factors with contact are preserved. Away from contact the optional factors are one.
* Success uses only the unordered pair of cap indicators and union of the two footprint masks at the specified slots. These are unchanged. This applies to **every** proposal, including the failures. With the proposals fixed, the set $S$ of successes is the same before and after each toggle. In particular all toggles on $S$ commute, act as involutions, and change parity by their number modulo two.

Strip off the common scalar $K_l$ of the exact flow, which is linear in log volume. Use as reference on each parity the product link Haar, the transported labels and their kernel measures, the compatible discrete sums, the invariant indicator and the optional factors. Include the common proposal law. On fixed $S$ these reference measures are carried to one another by any toggles with the indicated parity change. Indeed the slot permutation is fixed by the proposal data, and the preceding facts check the tests and kernels including those of zero mass. Leave in the log density $U$ the ordinary action, its corrections and the extended log interaction.

### Local cost and separation of switches

On each parity keep only terms of $U$ of range at most $R=m^4$ in the following sense. For ordinary terms take differences of successively localized densities using the uniform exponential bounds of [the switch estimates](WILSON_SYM27_SWITCH.md#2-estimates-on-the-terminal-action) and the extensions in [the fixed-volume proof](WILSON_SYM27_FIXED_VOLUME.md#5-cost-of-rejoining-the-rings). Use the fixed finite caps on the smooth sources. For the extended log terms use the capped rectangular diameter. Decrease the cutoff by a fixed factor, if necessary, to keep every time width below $R$. The omitted total is uniformly bounded by
$$
             \delta_m=C M^3 t\,e^{-c R}=o(1).                     \tag{3}
$$
Indeed $h,a$ are fixed, and for the extended terms summing the allocated norm over all cells gives the volume bound. For ordinary terms the exponential estimates include the taper, the path tails, and consecutive clamps of the regular correction. The caps of any whole time axis are much larger than $R$.

Denote the resulting density log by $U_R$. Terms on short time intervals use common formulas at both periods [as proved for the exact expansion](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods). In using those formulas near the old wrap use a single lifted interval. Near a switch one can instead use the common nominal pair of sheets in a time slab containing the whole graph with margin $2R$. Such slabs are disjoint and away from the old wrap. Other switches act there by either exchanging the two sheets throughout or keeping both in place. The two contributions are summed. Local readings of a record can use its full data, but it is the same transported record. Its connected footprint cannot cross a different successful band, and all references to it on a short support are relabeled together. In particular equality tests on repeated record readings are unchanged.

It follows for any state $X$ with success set $S$ and any subset $A\subseteq S$ that
$$
        U_R(\tau_A X)=U_R(X)+\sum_{j\in A} d_j(X),\qquad
                     |d_j(X)|\le C_4 m^3,                          \tag{4}
$$
where $\tau_A$ is the product of the indicated toggles. To see additivity, partition the short terms according to whether their time intervals meet a candidate graph's time range enlarged by a fixed stencil margin. They can meet at most one. Other intervals are simply translated or relabeled, including intervals through the wrap. For the bound on $d_j$, terms whose entire reading stays on one side of the graph match under the local translation. For a term of diameter $d$ that can change, each allocated cell has vertical distance $\le C(1+d)$ from the graph at its own spatial position. Use the spatial Lipschitz bound and the comparison of capped to ordinary distance. Summation of the exponential tails as in §4 gives $O(M^3)$, even if the graph's height oscillation is of order $M$. Merely counting its entire time range would lose a spatial power.

## 6. Parity, purity and the gap

Fix the proposals and success set, and take a state with at least $N_0=T e^{-C_3m^3}$ successes. The two sums of $\exp U_R(\tau_A X)$ over even and odd subsets have relative imbalance
$$
 \frac{|\sum_{A\ {\rm even}}-\sum_{A\ {\rm odd}}|}
      {\sum_{A\ {\rm even}}+\sum_{A\ {\rm odd}}}
     =\prod_{j\in S}\frac{|1-e^{d_j(X)}|}{1+e^{d_j(X)}}
     \le \exp(-N_0 e^{-C_4m^3}).                                  \tag{5}
$$
The sums in the left side include the weights just specified. Expand $\prod(1\pm e^{d_j})$ and use $2/(1+e^z)\ge e^{-z}$ for $z\ge0$. Choose $D>C_3+C_4+1$ also large enough for (2). Thus the right side is $o(1)$. By (3) the ratio of the two sums with the actual weights is $1+o(1)$ uniformly on this event.

For an integral proof that avoids any freeness assumption on the action of the toggles, integrate from parity zero on a fixed successful set $S$ against the reference measure. Each even summand gives the same parity-zero integral by a bijection. Each odd summand gives the parity-one integral on the same set by the same change of variables. Divide by $2^{|S|-1}$ and sum over $|S|\ge N_0$. This also integrates the common proposal randomness. Dropping the restriction on the parity-one side costs nothing for the upper comparison. Restoring $K_l$, equation (2) proves
$$
           (1-o(1))\,Z_B(n,n,n,s)^2
                     \le (1+o(1)) Z_B(n,n,n,2s).                  \tag{6}
$$
Use positivity of the original Wilson transfer with $z(s)=\operatorname{Tr}(T_B/\lambda_0)^s$. Then
$$
  1+e^{-s\gamma_B(n)}\le z(s)\le z(s)^2/z(2s)
                    =Z_B(n,n,n,s)^2/Z_B(n,n,n,2s).
$$
For all sufficiently large $m$ the ratio is below $1+e^{-1}$ uniformly over the runs. Hence $2^k\gamma_B(n)\ge 1/T$, proving (1) for $k\ge h+a$ and those sizes.

When $k<h+a$, $B$ is bounded by a fixed constant and $n\le C m$. The [elementary positive-kernel comparison](WILSON_SYM27_FIXED_VOLUME.md#6-original-transfer-and-the-other-sizes) already gives $\gamma_B(n)\ge\exp(-C B n^3)$ with a harmless adjustment for bounded small $B$. For the finitely many smaller $m$ use the preceding fixed-volume argument, allowing constants to depend on each resulting bounded terminal interval. The direct fixed-$m$ version of [the straight-cut estimate, §6](WILSON_SYM27_FIXED_VOLUME.md#6-original-transfer-and-the-other-sizes) first ensures the period assumptions by choosing $2^q m\ge C_* b_{k-q}$, then takes all further constants at this bounded terminal parameter range on that one box. This gives a strictly positive lower bound for $2^k\gamma_B(n)$ at each of the finitely many $m$. Increase $C$ in (1) to cover them.

**Boundary of the argument.** This is a refinement-uniform finite-volume statement conditional on the exact marked construction. A fixed physical gap as $m\to\infty$ would require a new bound, for example a short-clock purity estimate as in [the terminal test](WILSON_SYM27_TERMINAL_TEST.md). The number of windows here relies on a time period itself exponential in spatial volume.


## 7. Finite checks

The [Lean file](UnifiedTheory/Audit/WilsonBentSwitch.lean) verifies the even and odd recurrence and the imbalance bound for arbitrary lists with both odds and their reciprocals bounded below, with separate finite inequalities for errors, steps and counts. [The geometry replay](scripts/wilson_bent_switch.py) checks reachability against direct enumeration of admissible graphs on 135,168 small masks, checks 45 lists of rational odds, and checks 2,304,000 local integer equalities over all 64 toggle subsets, starting once at each parity. The last test uses a nonsymmetric polynomial of offsets through two ticks, both time wraps and bent spatial boundaries. [Recorded output](data/wilson_bent_switch.json). These tests do not verify the analytic assumptions, measure comparisons or the general geometric argument.
