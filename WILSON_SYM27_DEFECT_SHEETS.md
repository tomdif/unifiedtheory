# A surface avoiding retained records in a Wilson blocking history

24 December 2026 AST · Conditional research proof for review · [Exact flow](WILSON_SYM27_EXACT_FLOW.md) · [Straight cuts](WILSON_SYM27_QUIET_SLICES.md) · [Application to the transfer gap](WILSON_SYM27_BENT_SWITCH.md)

## 1. The change of scale in the cut construction

Use the exact positive representation and reverse sampling estimates of the [extended flow](WILSON_SYM27_EXACT_FLOW.md), with their stated analytic hypotheses. These are substantial assumptions. The argument here combines the grade estimates in the **reverse** direction with the locality of the normalized transitions in the **forward** direction. All reflections will be applied to the original Wilson measure.

Use terminal periods $m,m,m,T$ and $k$ doublings, with $b_k$ in a fixed compact interval of sufficiently large parameters and the required large minimum periods. At level $i$ the periods are multiplied by $2^{k-i}$. Put $d_i=1+k-i$, $V_i=16^{k-i}m^3T$. Thus $b_i\asymp d_i$ with constants depending on the fixed interval. Work on two independent rings. Write $F_i$ for the union of all retained footprints on either copy at level $i$, viewed in the common space of base cells. The time direction will be used in units of this level.

**Claim.** Fix a large constant $A_0$. For all sufficiently large **fixed** $h$ and all $k\ge h$, let $i=k-h$. There is a grid spacing $w\asymp 1+h$ in level-$i$ cells, dividing all four periods. Inside any specified time interval with room for $m+4$ grid layers, except with probability $\le C m^3 e^{-c m}$, there is a real periodic function $f$ on the spatial torus with these properties.

* Its values stay in the interval, with a grid layer of margin at each end.
* It is 1-Lipschitz in each spatial coordinate separately.
* No cell of $F_i$ has $|t-f(x)|\le A_0 d_i$, where the distance in time is periodic.

The constants may depend on $A_0,h$ and the flow constants, uniformly in $k,m,T$. The interval can be chosen away from the time seam. The graph can be chosen from finitely many functions for each torus. Later we take $h$ large and constant even as $m\to\infty$. This is the point of allowing the graph to bend. The [previous counting argument](WILSON_SYM27_QUIET_SLICES.md#3-the-records-already-present-at-the-terminal-level) used $2^h$ of order $m^3(1+\log m)$ to avoid inherited labels by a flat cut.

## 2. Local choices and the nonlocal footprint

First take one copy. At level $i$ let $J_i$ be the total grade of retained labels. For the step from $i-1$ to $i$ let $G_i$ be the total grade of newly **free** components in the joint history. Set $G_0=0$. Let $P_i$ be the sites of the following elementary choices, in level-$i$ units.

1. The centers of $\Gamma_i$, at zero including the initialization.
2. Above zero, the cells of designated large-displacement links in the split into $\chi$ and $1-\chi$.
3. Above zero, projections of the anchors of selected smooth factors and optional contacts in [the positive expansion](WILSON_SYM27_MARKED_FLOW.md#4-one-step-before-the-logarithm).

The term *elementary* excludes every old retained label. The disjoint partition into components gives
$$
 |P_i|\le J_i+G_i,\qquad J_{i-1}\le J_i+G_i.                     \tag{1}
$$
Each choice has grade at least one and every incoming label pays its full grade. For the physical subset $P_i^0$ use just 1 and 2. The third set can be bounded above by independent trials, as described below.

We will use three geometric facts, for a fixed $A$.

* $F_0$ is within $A d_0$ of $\Gamma_0$.
* Each cell of $F_i$ is within $A d_i$ of a member of $P_i$ or of the projection of a cell of $F_{i-1}$.
* Each cell of $F_i$ is joined to a center of $\Gamma_i$ by a chain in $F_i$ of steps at most $A d_i$.

Here take one copy throughout or the union on the two copies. Distances are periodic maximum distances. Indeed the table of [readings](WILSON_SYM27_MARKED_FLOW.md#4-one-step-before-the-logarithm) has bounded multiples of $b_i$ as radii for every new token, even for the fixed list of smooth and optional grades. The reading of an old label is an enlargement of its projected footprint, with no radius proportional to its grade. The connection to a center is [the footprint geometry of the extended representation](WILSON_SYM27_EXACT_FLOW.md#4-matching-arcs-of-different-time-periods). In particular a retained component has at least one current center. It is not necessary that its individual cells have local definitions.

## 3. A probability estimate on a whole torus

We first prove a bound only for counts proportional to $V_i$ divided by a fixed polynomial of $d_i$. At every sufficiently early level $i$ with $d_i$ large, for some fixed $a,\delta,C>0$,
$$
 {\bf E}\exp(a d_i (J_i+G_i))\le
                  \exp(C V_i e^{-\delta d_i}).                     \tag{2}
$$
All the variables here are on the exact positive history. Use the composition of reverse kernels in §3 of the extended representation. At an intermediate level $j$ one has the crude bound
$$
             {\bf E}\exp(a_1 b_j J_j)\le \exp(C b_j V_j) .
$$
For a small $a_1>0$ this follows from the grade majorants (5) of the marked flow, with $r_s\ge c s$ for grade $s$, and the optional majorants. The record kernels integrate to their stated masses. The ordinary action has magnitude $O(b_j V_j)$ on its support and the extended error has its full-volume bound. For the denominator take the empty family with all links in a fixed sufficiently small cap. This is the argument for [the terminal grade estimate](WILSON_SYM27_QUIET_SLICES.md#3-the-records-already-present-at-the-terminal-level), allowing $b_j$ to grow.

Take $j=i+\lfloor(k-i)/2\rfloor$. All $b_z$ for $i-1\le z\le j$ in range are at least $c d_i$. At each reverse step $z$ from $j$ down to $i$, the conditional occupancy bound [extended flow (3)](WILSON_SYM27_EXACT_FLOW.md#1-statement) gives
$$
 {\bf E}[\exp(a d_i G_z)\mid\text{extended output at }z]
          \le \exp(C V_z e^{-c' d_i}).
$$
Indeed dominate the free indicators by independent Bernoulli variables with parameters $t_C$ by sequential conditional sampling, then sum $t_C e^{a d_i j_C}$ at anchors. Choose $a$ small relative to both this rate and $a_1$. At $z=0$ the free grade is zero. By (1), $J_i+G_i\le J_j+\sum_{z=i}^j G_z$. Iterating the conditional estimates proves (2), since $\sum_{z=i}^j V_z\le 16 V_i/15$ and $b_j V_j\le C d_i 16^{-\lfloor(k-i)/2\rfloor} V_i$. Stopping halfway preserves a large exponential parameter even for labels which survive every one of these steps.

## 4. Reflecting at the original spacing

We need the following simultaneous estimate. Let $L_i$ be the least power of two at least $A_1 d_i$ with $A_1$ sufficiently large, fixed after $A,A_0$. For a list of $n$ level-$i$ boxes of radius $L_i$ with centers separated by at least $K_0 L_i$,
$$
       \Pr\{\text{every box meets }P_i\}\le e^{-\epsilon d_i n}.   \tag{3}
$$
Here $K_0$ can be any sufficiently large absolute constant after $A_1$ is fixed. The rate and the lower threshold on $d_i$ may depend on both. A fixed enlargement of the box radii is allowed by enlarging the separation constant. We give the details since a global bound on total grade alone does not imply (3).

The forward joint law for the links and marks is the original periodic Wilson measure followed by the normalized transitions of [the local test, §3](WILSON_SYM27_QUIET_TEST.md#3-marks-that-can-be-charged-at-their-own-sites). All repairs, the greedy marking in the 16 offsets, the noise choices and the test updates have fixed local stencils. For the greedy decision use the finite number of preceding offset classes. A pin is a translate of a fixed independent group noise and the polar convention is local. A rooted tree uses only its own cell. The split into designated links uses the actual physical displacement about the center $T_{i-1}^{[N]}(V)$ truncated at $N=O(b_{i-1})$ [in the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#4-a-reference-with-a-specified-output-mask). It is an independent binary split given those physical variables. Thus the event that a level-$i$ box meets $P_i^0$ is a function of original links and independent seeds within a box of radius $C L_i 2^i$ at the original spacing, translation covariant under translations by $2^i$ fine cells. One can see the radius directly from $\sum_{r=0}^i 2^{-r}d_{i-r}\le C d_i$. No retained-label connectivity decision is used in this event.

For precision about the forward coupling, at fixed extended input the original transition has mass one. The designation split and the expansions of the old smooth and optional factors are partitions of the very same measure. Conditional on the old data, a positive factor $1+\psi$ selects its second summand with probability $\psi/(1+\psi)$, and the analogous smooth-factor probability is bounded by three times its envelope. Auxiliary dummy vectors integrate to one. Therefore in forward order one may draw the physical transitions and marks, use independent split uniforms and add the selected factors at their prescribed steps. The summation and disintegration in [the exact flow, §3](WILSON_SYM27_EXACT_FLOW.md#3-induction) give exactly the reverse law used in (2). In particular optional choices at a fixed anchor, even if their actual probabilities read an old record, have union probability bounded by $C e^{-c d_i}$ by [the optional and smooth bounds](WILSON_SYM27_MARKED_FLOW.md#2-inductive-data). They admit independent uniform dominating trials at the different anchors, by using an anchor uniform for the union before sampling the rest conditionally. This domination only needs the uniform summable bounds on the conditional probabilities.

For $P_i^0$, first take translates on a grid of tiles of side $B_i$, a fixed power-of-two multiple of $L_i$ large enough to contain the enlarged box strictly inside each tile. At fine spacing use side $2^i B_i$. Each number of tiles along an axis is even since $2B_i$ divides $2^{k-i}$ for sufficiently large $d_i$. Let $D_i=V_i/B_i^4$ be their total number. After integrating the independent seeds, the tile test is a nonnegative local function between zero and one of the fine links in its interior. The probability for any specified $n$ translates is bounded by
$$
       \Pr\{\text{fully reflected dissemination}\}^{n/D_i}.     \tag{4}
$$
A direct proof uses one axis as time, grouping tiles into whole layers. Each layer yields a real integral kernel on the two boundary cuts. Split on-plane faces equally between adjacent layers. Its adjoint is the reflected layer with reversed links inverted. Schatten Hölder bounds the trace of the product by the product of the layer norms with exponent the even number of layers. Each norm to that power is the trace of the alternating layer and its reflected copy. The unmarked normalization is unchanged. Repeat on the other axes. This gives one fully disseminated term per original tile raised to $1/D_i$. Empty tests give one, and a reflected starting orientation gives the same disseminated integral by translation or reflection. All kernels are bounded on finite products of compact groups. This proves (4) without any reflection assumption on the later actions.

Drop every factor except the tiles of the original orientation in all four axes. There are $D_i/16$ such tiles, and their joint expectation uses the ordinary forward histories because the seed sets are disjoint. Occurrence forces at least $D_i/16$ distinct physical choices. By (1), (2) and exponential Markov the probability is at most $\exp(-c d_i D_i)$ since $B_i^4 e^{-\delta d_i}\to0$. This proves (3) for a specified subset of tile centers and the physical choices.


For arbitrary centers round each to the nearest multiple of $L_i$, enlarge the physical test radius to $2L_i$ and use a sufficiently large fixed tile multiple as above. A fixed positive fraction of the centers agree modulo $B_i$ and thus sit on a common shifted tile grid. The selected rounded centers are distinct. The preceding bound applies there with a decreased rate. For the third type of choices the separated boxes use disjoint dominating trials. Their union probability per box is at most $C L_i^4 e^{-c d_i}$. If every box meets $P_i$, some subset of at least half of the boxes meets either the physical choices or the dominated choices. Sum over the subsets at a cost at most $2^{n+1}$ and decrease the rate. This proves (3), also for two rings by the same subset argument.

## 5. Removing the locality requirement on footprints

For a separated list of balls of radius $L_i$ as in (3) we claim, possibly decreasing $\epsilon$,
$$
           \Pr\{\text{every ball meets }F_i\}
                              \le e^{-\epsilon d_i n}.            \tag{5}
$$
A retained label can be arbitrarily large, so it would be incorrect simply to reflect its test in (4).

Here are choices ensuring that all losses in the induction are constant. Fix $K_0$ large enough for (3). Choose a fixed integer $D$ so $2^D>10^4 K_0$. Increase the lower threshold on $d_i$ so that $L_{i-r}\le4L_i$ for $0\le r\le D$ in range. An occurrence at a parent center $x$ is called direct if a projected member of any $P_{i-r}$, $0\le r<D$ in range, lies within $8L_i$ of $x$. Backtracking the second geometric fact of §2 through any number of steps gives total distance error at level $i$ at most $C_A d_i$, since
$\sum_{r\ge0}2^{-r}(d_i+r)\le4d_i$ and rounding of the composed cell projection costs at most one per axis at the final scale. Take $A_1$ large enough to make this error and individual chain steps $\le L_i/100$. If $i<D$, a hit is necessarily direct, by the initial bound at level zero.

For $i\ge D$, take a hit that is not direct. Starting at the hit follow its chain to the associated current mark. The chain has to exit distance $8L_i$ from $x$. Take the first points reaching distances $2L_i,3L_i,4L_i,5L_i$. By the backtracking bound each is within $L_i/100$ of a projection from $F_{i-D}$. There are thus four points of $F_{i-D}$ whose projections have mutual separations at least $0.9L_i$ and lie within $6L_i$ of $x$. Round the points themselves to the nearest grid of step $L_{i-D}$, so the four balls there of radius $L_{i-D}$ hit $F_{i-D}$. These centers are separated by at least $K_0 L_{i-D}$ by the choice of $D$. Indeed distances between their fine preimages are bounded below by $2^D$ times projected distances minus $2^D$ for rounding. Different separated parents also give separated children. The number of possible child quartets per parent is bounded by a fixed $C_D$ since the scale ratio is fixed.

Among $n$ simultaneous hits either at least half are direct, or at least half produce these quartets. In the first case at least $n/(2D)$ parents use the same earlier level. Cover each lifted radius-$8L_i$ neighborhood there by a bounded number of balls of radius $L_{i-r}$. To preserve the required separation across parents, take if necessary a fixed fraction of the parents farther apart (for example by greedy packing to separation $100 K_0 L_i$). The number lost is bounded by a fixed geometric factor in dimension four. Use (3) on the chosen earlier level and sum over the choices. In the second case use the induction hypothesis on at least $2n$ separated child balls. In both cases the number of sublists and covering choices is at most $C_1^n$ for fixed $C_1$. Thus the bound to prove follows from
$$
       C_1^n e^{-c_1 d_i n}+C_1^n e^{-2\epsilon d_{i-D} n}
                            \le e^{-\epsilon d_i n}
$$
for $\epsilon<c_1/2$ and sufficiently large minimum $d_i$, omitting the second term at the base. No independence between different levels was used.

## 6. A graph through good sites

Use grid step $w=L_i/16$ (with $L_i\ge16$). On the torus in these units call a site bad if its radius-$L_i$ ball in cells meets $F_i$. For a list of $s$ distinct bad grid sites one can extract a $K_0 L_i$-separated sublist of size at least $c_2 s$ by packing. Hence any prescribed such list has probability at most $\exp(-\epsilon c_2 d_i s)$ by (5).

Inside the given interval take a grid level zero with one grid layer of clearance below and at least $m+1$ layers above. From all level-zero sites allow paths inside heights $0,\ldots,m$ with the following moves.

* Move up by one at fixed spatial site if the destination is bad.
* Move down by one, either at the same site or with one nearest-neighbor spatial step.

If height $m$ can be reached there is a simple such path of length $j\ge m$ by deleting loops. At least half the moves land on distinct bad sites by upwards steps. For each start there are at most $8^j$ paths. The number of starts is $(2^h m/w)^3\le C_h m^3$. By (5) and summing the geometric series, the probability of reachability is $\le C m^3 e^{-c m}$ after fixing $h$ sufficiently large. This proof is for a prescribed interval and requires no independence between intervals.

Otherwise let $g(x)$ be one plus the maximum height reached in the column over $x$. Then $1\le g\le m$, its graph consists of good sites, and $|g(x)-g(y)|\le1$ at spatial neighbors by the downward rule. Interpolate $w g$ multilinearly on spatial cells of this grid. The resulting real graph is separately 1-Lipschitz with the required margins. A spatial point is within one grid spacing in each coordinate of a corner and its height differs by at most three spacings from the corner height. With $L_i\ge100 A_0 d_i$ the full band in the claim lies inside the tested balls. This proves the assertion of §1.

**Use of this statement.** Reaching a good surface uses only a polynomial number of starting columns and a path summation at one prescribed box. The [switch argument](WILSON_SYM27_BENT_SWITCH.md) uses the original frequencies of failure averaged over disjoint time intervals. It does not take a union bound over an exponentially long time circle.

