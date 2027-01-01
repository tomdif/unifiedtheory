# A thermal cut compared to the vacuum, uniformly through refinement

24 December 2026 AST · Conditional proof for review · [Bent switches](WILSON_SYM27_BENT_SWITCH.md) · [Localized inverse](WILSON_SYM27_REVERSE_TV.md) · [Low-energy consequences](WILSON_SYM27_LOW_PROJECTOR.md)

## 1. A one-sided comparison on the original fine cut

Use the four-dimensional $SU(2)$ Wilson transfer, its full gauge projection, all electric sectors, and the runs satisfying the analytic hypotheses of the [exact extended flow](WILSON_SYM27_EXACT_FLOW.md) and [rare-footprint proof](WILSON_SYM27_DEFECT_SHEETS.md). Take $k$ dyadic steps, $b_0=B$, $b_k$ in a fixed compact interval above a sufficiently large threshold. One unit contains $D=2^k$ original ticks. Use a spatial cube of side $Dm$ and a time circle of length $DT$ with $m,T$ integers at least fixed constants. Assume the run conditions for these sizes through $k$. They then hold at all longer integral times in the same units. Denote by $\mu_T$ the single-cut probability law of all original spatial links on the ring and by $\pi$ the stationary vacuum cut law on the same spatial cube. Put $z(T)=\operatorname{Tr} K^{DT}$ where $K$ is the original transfer divided by its Perron value.

Fix $h$ sufficiently large with $k\ge h$, put $i=k-h$, $b=b_i\asymp 1+h$, $M=2^h m$, $t=2^h T$. For every event $A$ of the fine cut, we propose
$$
 \boxed{\displaystyle
     \mu_T(A)\ \le\
        \frac{\exp(C b^2 M^3)}{z(T)}\,\pi(A)+ C M^3 e^{-ct}.}          \tag{1}
$$
Here the constants can be taken independent of $h,k,m,T$ once their indicated lower cutoffs and the parameter interval are fixed. In particular for fixed $h$ the logarithmic cost is at most a constant times the **terminal spatial volume**. Taking a larger $h$ increases the available rate of the additive error in terminal units.

A comparison of measures with an additive error needs care for very small events. We will use an arbitrary ring of length $DS$ with $S\ge T$, join it to the first, and take $S\to\infty$. For each partial graph of the join we compare a positive part of the **conditional** fine probability, so the error in (1) is not multiplied by the price of the join.

## 2. Arbitrarily small fixed curvature in the good region

We first strengthen the [rare-footprint estimate](WILSON_SYM27_DEFECT_SHEETS.md#5-removing-the-locality-requirement-on-footprints). Take any sufficiently small **fixed** $u>0$, chosen for the boundary filling in §4. At level $i$ a site is bad if in either one of two independent rings its cell is in a retained footprint or any of its based plaquette amplitudes exceeds $u$. The periods can differ in time, and tests are taken in corresponding local coordinates on their common interval. For level-$i$ balls of radius $L$, a sufficiently large fixed multiple of $b$ rounded to a power of two, and centers separated by at least $K_0 L$, one has
$$
        \Pr\{\text{all }n\text{ balls see a bad site}\}
                           \le e^{-c_1 b n}.                          \tag{2}
$$
Use intervals within a common half of the shorter circle, or require separation in both periodic metrics. Constants may depend on $u$ and any fixed enlargement of the balls. Only large enough $h$ is used.

Here are details concerning the smaller threshold $u$, which need not be comparable to the invariant threshold $\tau$. Use a fixed number $a$ of reverse steps ending at $i$ and the fixed tolerance $\zeta>0$ of [the local refinement argument](WILSON_SYM27_QUIET_SLICES.md#2-fixed-number-of-local-refinements), decreasing the target to $u$ if necessary. On rectangular patches, in every direction, the same implication follows by clamping each coordinate on the lifted cover as in [the qualification proof](WILSON_SYM27_BENT_SWITCH.md#3-qualification-from-the-exterior). More explicitly, start at level $i+a$ with a patch free of all retained footprints. Its interior has face amplitudes at most $\tau$. On its clamped completion, the exact stationary string of the selected length reduces the maximum below $u/4$. With no retained or free pins in the required readings, the displacements on the string are the compact ones. Each $\le\zeta$ and the cutoffs in the centers cost together at most $C_a(\zeta+e^{-c\min b_j})$ in amplitude by the uniform Lipschitz estimates. For the string, all patches needed can be covered by balls of radius $C_a L$ about the projections of the tested centers. These include the finite center stencils of order $b_j$, the fixed collars for the invariant and any prescribed extra fixed multiples of $b_j$. Here $b_j\asymp b$ on the $a$ steps. We take $h$ large after $a$.

For any given ball a failure of these sufficient conditions consequently requires at least one of the following, at one of finitely many levels.
 
* A retained footprint hits an enlarged patch.
* A free component in the reverse law hits an enlarged patch.
* An unpinned compact coordinate away from all pins has $|Y|>\zeta\sqrt{b_j}$, using the parameter $b_j$ of that step. Allow a buffer of radius $C b_j$ around the coordinate, free of pins, by including that buffer in both preceding tests.

The first kind on a separated list has the bound (2) by the footprint estimate. Enlarge the separation and cover each patch by a bounded number of balls at the corresponding level. The second kind is conditional on the extended output. Use the independent domination with incident bounds [extended flow (3)](WILSON_SYM27_EXACT_FLOW.md#1-statement). For clarity, if a single entry can hit several patches, count all its hits with multiplicity. The number $n_C$ hit by an entry of grade $j_C$ satisfies $n_C\le C'j_C$ by the cover by $j_C$ balls of radius $C b_j$ and packing. For $q$ prescribed patches,
$$
       \sum_C t_C(e^{\alpha b n_C}-1)
               \le C q L^4 e^{-c b}
$$
by summing the incident bound over those patches, with sufficiently small fixed $\alpha>0$. The probability of at least $q$ hits, counting repetitions, is $\le\exp(-\alpha b q+C q L^4e^{-c b})$. This handles even free entries which are too large for a single patch.

For the last kind condition on the extended output and all free entry choices and records at that step. On a pin-free buffer about an indicated vector, condition further on every vector outside the buffer. The untilted conditional inside differs in the one-vector marginal from that with zero exterior by a log ratio at most $C b e^{-c b}$ by [the conditional density comparison (7)](WILSON_SYM27_LOCAL_SAMPLING.md#3-from-an-oscillation-to-a-density-ratio). Compare the two exterior values with the same free set. The regular potential at zero with zero exterior has the gradient bound of [the compact reference, §§2,4](WILSON_SYM27_COMPACT_REFERENCE.md#2-estimates-on-the-compact-law). The zero-exterior exponential moment there therefore gives a tail $\le C e^{-c_\zeta b}$. The actual tilt costs at most $C b^4 e^{-c b}$ in log ratio on the buffer, from the sum of the incident envelopes in [the extended flow (5)](WILSON_SYM27_EXACT_FLOW.md#3-induction). The conditional tail bound holds for every value of the other vectors outside the buffer. For disjoint buffers it thus multiplies by successive conditioning. There are at most $C L^4$ possible slots per patch. This proves the required exponential estimate for the third kind.

For a list of failures, a fixed positive fraction uses the same level, kind and ring. Packing or a fixed enlargement of the separation suffices to have disjoint buffers and the separations required after projection. Summing over the sublists and covering choices costs $C^n$ times at most a fixed power of $L$ per selected ball. This is absorbed for sufficiently large $b$. The resulting assertion (2) is an estimate of events on the two level-$i$ marginals. Earlier or later history variables do not enter the definition of bad sites.


## 3. Linearly many possible graphs

Choose a fixed large $C_w$ so $w=\lceil C_w b\rceil$ contains all data collars, chain steps, exclusions, fixed small-degree caps and invariant tests with the margins of [the bent switch](WILSON_SYM27_BENT_SWITCH.md#4-filling-between-two-jagged-boundaries). Take $L$ in (2) a large dyadic multiple in the sense $100w\le L\le Cw$. The spatial periods are divisible by $L$ after increasing the lower cutoff on $h$. We write $s=2^h S$ for the longer period, $s\ge t$, and work in corresponding subintervals of $[t/3,2t/3]$ on the two circles. We need a finite catalog of integer graphs $g$ on the spatial torus, changing by at most one per spatial nearest-neighbor step. A graph clears if the entire band $|r-g(x)|\le 12w$ sees no bad site in either ring. We show that
$$
 \begin{gathered}
 |\text{catalog}|\le (t/L)e^{C M^3},\\
 \Pr\{\text{fewer than } c t/L\text{ distinct catalog graphs clear}\}
                                      \le C M^3 e^{-ct}.             \tag{3}
 \end{gathered}
$$
Use a space-time grid of step $L/16$ on a subinterval with $N\asymp t/L$ vertical steps and ample margins. Call a grid vertex bad if its radius-$L$ ball meets any bad site. An arbitrary list of $n$ distinct bad grid vertices costs $\le e^{-c b n}$ by (2) and packing. Allow paths beginning anywhere on the bottom layer with the following moves.

* A straight up step costs one on arriving at a good vertex and zero on arriving at a bad one.
* A down step, with either no spatial change or one nearest spatial step, is free.

If a path reaches the top at cost $\le N/4$, delete loops to make it simple without increasing cost. At least half its steps are upwards, so at least a quarter of its length consists of upward arrivals at distinct bad vertices. Summing over the bottom sites, the lengths $j\ge N$ and at most $8^j$ paths per start and length costs $\le C M^3 e^{-c b N}$. Since $L\asymp b$, this is the error in (3).

Otherwise for each budget $p=0,\ldots,\lfloor N/4\rfloor$ take the height in each column one above its highest reachable site at that cost or less. All these vertices are good, else they would also be reachable. The heights change by at most one at neighbors by the down step rule. The next budget reaches every one of the preceding graph vertices, so the graphs are strictly increasing in every column. Multiply by the grid step, extend by multilinear interpolation in space and round down, keeping the time offset. At each grid vertex the original value is recovered, and the resulting integer graph changes by at most one at neighbors. All the required bands are covered by the tested balls by the same spatial Lipschitz estimate as in [the one-graph proof](WILSON_SYM27_DEFECT_SHEETS.md#6-a-graph-through-good-sites).

Use all graphs obtained from nearest-neighbor height functions in the allowed range as the catalog. One initial height has at most $N+1$ choices and each edge of a spanning tree has at most three increments, giving (3). Counting many graphs removes a factor proportional to the length of the time circle from the final comparison.

## 4. A fixed-graph join of unequal circles

Fix $g$ in the catalog. Use the **qualification** and **success** of [§§3–4 of the bent switch](WILSON_SYM27_BENT_SWITCH.md#3-qualification-from-the-exterior) at this graph. Every clear graph qualifies. In detail, the interior vertices satisfy $g(x)-4w<r<g(x)+4w$ and we allow changes of the links with at least one interior endpoint. For qualification require an empty footprint band of width $9w$ on either side and amplitudes $\le u$ on the exterior-only faces in the indicated collar through distance $8w$. This is an exterior test including the fixed label families. For success require empty bands of half-width $3w$ and the links based in $|r-g(x)|\le 2w$ in fixed identity caps in both rings. Given qualifying exterior, success has conditional probability at least
$$
                              e^{-C b^2 M^3}.                         \tag{4}
$$
Indeed use the two spatial connections along the jagged boundaries, the three-dimensional gauge filling and the Haar caps in [the filling proof](WILSON_SYM27_BENT_SWITCH.md#4-filling-between-two-jagged-boundaries). These use only the fixed small $u$, the fixed invariant margin and widths much larger than the data collars. The exterior witnesses are unchanged. All new affected unmarked tests pass, regardless of the interior choices in the smaller caps. No record kernel or optional factor reads a changed link at a qualifying graph. The total number of cap choices is $O(M^3 w)$ on both copies. The ordinary action and corrections cost at most $C b$ per site within a fixed multiple of $w$ from the graphs. Beyond this use the charged word, taper and consecutive-clamp tails as in [the conditional cost estimate](WILSON_SYM27_FIXED_VOLUME.md#4-conditional-cost-and-success-on-the-pair), counting at most $C M^3(1+r)$ sites in a radius-$r$ graph neighborhood. The extended error is bounded by its allocated norm with the same summable tails outside the collar. This costs altogether $O(b^2 M^3)$, including the Haar cap volumes. These are comparisons of integrals with the same exterior.

On success, map both fields to one ring of length $t+s$. At each spatial column use the following time relabeling for all slots based at $r$.
$$
 \begin{array}{c|cc}
     &r<g(x)&r\ge g(x)\\ \hline
 \text{first ring}&r&s+r\\
 \text{second ring}&s+r&r
 \end{array}                                                        \tag{5}
$$
The corresponding ranges have exactly one preimage. The original wraps are preserved. Only adjacencies crossing the two copies of the interface can change. Their faces have small amplitudes by the identity caps and the affected tests pass. The map leaves the fine neighborhood of time zero on the first ring in the natural corresponding coordinates, with a time translation by $s$ on its negative-time side before taking residues.

Transport complete records. The footprint and data collars cannot cross the cut by the step bound and the empty bands. All ancestral projections remain on the respective sides with the required margins. The argument of [the matching-arcs proof](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods) applies, as in [the bent join](WILSON_SYM27_BENT_SWITCH.md#5-many-switches-on-the-same-pair). In particular this transports the single-label kernels and optional factors, also for high grades. At fixed graph the relabeling is injective on the summands with their record variables and preserves the underlying product Haar factors. No inversion of an individual zero weight is used.

We give details of the cost when $s/t$ is unbounded. The volume scalars match since log scalars are linear in volume. For any assignment of ordinary densities on the two sources and the target, compare at paired sites to the distance from the two interfaces in their **own** rings. Equivalently, remove each interface and compare on its common arc. A point on the first arc has a matching ball of radius a fixed small fraction of the distance from its ends, with distances measured in that column, less a fixed rounding margin. Its arc length is $t$. On the other arc use its own length $s$. Spatial positions within radius $r$ change the height by at most $3r$, so the same small fraction works in all four directions. The radii may be taken below the quarter-caps for the respective source and target. There is no cutoff at $t/4$ on the long arc. The loss summed over the short-distance zone and exponential tails is at most $C b^2 M^3$, as in (4).

For the extended error allocate each term uniformly on its support on both sides. Terms in a matching ball with short time support have the identical formula with the relabeled data. This follows from the short support argument of §4 of the extended flow, which uses only the common shorter time cap and identical spatial periods. In the two comparisons these shorter caps are $\lfloor t/4\rfloor$ and $\lfloor s/4\rfloor$ respectively. If an axis other than time is complete, its length is unchanged. A support leaving a matching ball about one of its sites has capped diameter at least a fixed multiple of the ball radius, since the capped metric bounds ordinary distance below up to a constant. Thus the unmatched allocation at a site of column distance $q$ from its nearer interface costs at most
$$
                    C e^{-D_0 x_i} e^{-\lambda(cq-Hb-C)_+}
$$
with $D_0,\lambda,H$ the constants of the error representation. Sum separately along the two arcs. This gives the same bound as in (4) uniformly in $s$. Consequently the unnormalized source measure on success at a given graph is carried into at most $e^{C b^2 M^3}$ times the unnormalized target measure, including its volume scalar. The argument works for any nonnegative test in the image coordinates.


## 5. Local comparison of the original observable

Let
$$
    f_T(X)=\Pr_T(A\mid X)
$$
for the actual extended state $X$ at level $i$. The reverse disintegration samples the original cut from it. Whenever an allowed first-ring state $X$ and a joined state $Y$ agree on the extended data within time distance $t/5$ of zero, with records transported as in (5), one has
$$
                           |f_T(X)-f_{S+T}(Y)|\le C M^3 e^{-ct}.     \tag{6}
$$
Use versions from the disintegration on the full-measure sets of actual outputs.

We detail this application of [the reverse locality argument](WILSON_SYM27_REVERSE_TV.md#2-one-reverse-step). Work from the original cut upward specifying required domains exactly as there, with $q_v=\lceil\delta t(1+v)^2\rceil$ on the step of output level $i-v$, $v\ge0$. Here $b_{i-v-1}\le C(b+v+1)$ on the steps present. Choose $\delta>0$ small, then $t\ge C' b$ large enough relative to all fixed collar multiples. The collar sum in level-$i$ units fits inside $t/20$ by summing $2^{-v}(q_v+C(b+v+1))$. All domain widths, enlargements and readings lie below the short time caps with spare margin.

At each step compare two **actual** reverse computations whose required output data agree. The one-domain approximations of §2 there use the same kernel on the common patch. Indeed free entries fully contained there have identical integrals with identical collars and exclusion tests. The varying compact terms and the data needed by the center have finite collars. Tilt terms kept inside the patch use the short support agreement of the extended flow, including earlier projected errors and the compact log-density comparisons with their priorities restricted to those readings. Whole-time terms cannot enter. Pinned records with remote data are identified under their full label transports. The lifted translations identify the one-cell tree gauges with their Haar draws. Thus we may couple the required input marginals of the two actual steps using the two errors against a common restricted calculation. This needs no assumption that arbitrary samples from a truncated kernel extend to an allowed full torus.

Starting at $i$ and coupling down to zero, the chance of a first disagreement is bounded by
$$
    C M^3(1+t)^4\sum_{v\ge0}16^{v+1}(1+b+v)^p
                            e^{-c'\delta t(1+v)^2}
                   \le C' M^3 e^{-c''t}.
$$
This uses only the polynomial-in-parameter one-step costs of the reverse proof. If $i=0$ the fine cut already agrees. This proves (6). The events in $A$ may have arbitrarily complicated dependence on all the original spatial links.

## 6. Taking the comparison in the right order

Use the product probability on the two extended rings. Let $\delta_t=C M^3 e^{-ct}$ cover the error of (6). For a fixed graph let $Q_g$ denote qualification and $S_g$ success. For *each* qualifying exterior and any allowed filling of it, the positive part
$$
                         F=(f_T(X)-\delta_t)_+
$$
is bounded by $f_{S+T}(Y)$ for **each** successful refilling of that exterior and subsequent join. Indeed all changes are far from the agreement slab of (6). Therefore by (4) and integration over the exterior,
$$
       {\bf E}_{T,S}[\mathbf1_{Q_g} F]
          \le e^{C b^2 M^3}
             {\bf E}_{T,S}[\mathbf1_{Q_g}\mathbf1_{S_g}
                               f_{S+T}(Y)].
$$
The inequality holds by integrating the original filling and successful refilling conditionally independently at the fixed exterior. There is no conditioning on a selected graph or on clear interior links. The injection (5) with its measure comparison then gives
$$
       {\bf E}_{T,S}[\mathbf1_{Q_g} F]
          \le e^{C' b^2 M^3}
            \frac{z(T+S)}{z(T)z(S)}\,\mu_{T+S}(A).                  \tag{7}
$$
The top transfer factors in the partition ratio cancel exactly.

Outside the exceptional event in (3), the sum of qualification indicators is at least $ct/L$. Since $0\le F\le1$, summing (7) over the catalog and dividing by this lower count gives
$$
       \mu_T(A)\le C M^3 e^{-ct}
                +e^{C b^2 M^3}\frac{z(T+S)}{z(T)z(S)}
                                      \mu_{T+S}(A).
$$
We used $f_T\le F+\delta_t$ **after** the comparison. This keeps the first term small even when the second coefficient is very large. Finally at fixed lattice let $S\to\infty$ through integers. The normalized transfer has a simple Perron eigenvalue one and a finite trace at positive integer times. Thus $z(S),z(T+S)\to1$ and the one-cut law tends to $\pi$ in total variation by the positive spectral expansion on the diagonal. This proves (1).

The rate in (1) is obtained without a numerical estimate of the original gap. The argument uses the strong analytic hypotheses of §1. Its application to control of concentration on rare vacuum sets is given in [the low-energy calculation](WILSON_SYM27_LOW_PROJECTOR.md).

