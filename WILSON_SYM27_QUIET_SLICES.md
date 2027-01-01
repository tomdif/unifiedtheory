# Finding common quiet locations below the terminal scale

23 December 2026 AST · Conditional proof for review · [Extended flow](WILSON_SYM27_EXACT_FLOW.md) · [Finite curvature test](WILSON_SYM27_QUIET_TEST.md)

## 1. Statement

Assume (1)–(3) of the extended flow and its reverse sampling construction. At level $k$ take periods $m,m,m,T$ with $m\ge C_* b_k$ and $b_k$ in a fixed compact interval of sufficiently large parameters. Work on two independent copies of the normalized measure in (2) there. Constants below can depend on the compact interval, and we can increase the lower threshold and the minimum allowed $m$.

Fix any sufficiently small target amplitude $u>0$ independent of $m$ and an arbitrarily large constant $K_1$. There is a choice
$$
     2^h\asymp m^3 (1+\log m),\qquad l=k-h,\qquad
     M=2^h m,\qquad t=2^h T,\qquad L=1+\log m                         \tag{1}
$$
used when $k\ge h$. In particular $cL\le b_l\le C L$. At level $l$ take a deterministic list of disjoint time intervals in the two copies in matching locations. Each has an inner band of radius $K_1 b_l$ about its center, with the full spatial torus included. Call the location quiet if on this band in **both** copies

* no cell belongs to any retained footprint,
* every based plaquette has amplitude $e_p=|1-U_p|/\sqrt2$ at most $u$.

There are fixed $C_2,C_3$ such that with
$$
              P=M^3 L^2,\qquad T\ge\exp(C_3 P)                        \tag{2}
$$
the number of quiet locations is at least $T\exp(-C_2 P)$ except with probability tending to zero as $T\to\infty$ at fixed $m$. The bad probability can be bounded by $C e^{C_2 P}/T$ by choosing larger constants. All estimates are uniform in $k\ge h$. The list can have gaps between the bands of any fixed multiple of $b_l$ required below, and can avoid the origin by such a margin. Quiet locations are only a device for proving that enough exterior conditions will hold. No switch decision will test the hidden reverse history.

## 2. Fixed number of local refinements

For some fixed integer $a$ and fixed $\zeta>0$, the following condition suffices to obtain the small amplitudes in the conclusion. Use a wider band at level $l$, with radius $W=\lceil K_2 L\rceil$. At level $l+r$, $0\le r\le h$, write $J_r$ for its time projection using cell division $r$ times, with all spatial sites included. In particular
$$
             |J_r|\le C M^3 2^{-3r}(1+W 2^{-r}).                     \tag{3}
$$
Require no retained footprints on $J_r$ for $0\le r\le a$, no free component meeting $J_r$ in the reverse step from $l+r$ to $l+r-1$ for $1\le r\le a$, and displacements $|t_j Y|\le\zeta$ there in those steps, $t_j=b_j^{-1/2}$ at input level $j=l+r-1$. The required $K_2$ is fixed after $a$ and the collar coefficients.

Indeed on the interior of $J_a$, $I_{l+a}=1$ and no marks give amplitude at most $\tau$. Take $a$ a sufficiently large fixed multiple of the group length in (1) of [the curvature test](WILSON_SYM27_QUIET_TEST.md#2-a-test-using-finitely-many-virtual-refinements). On a regular completion with maximum $\tau$ those grouped contractions give final maximum less than $u/4$. Complete on the cover by clamping in time to an interior subinterval, using the spatial periodic lift. Clamping collapses or copies each face. Compare the exact stationary string there with the finite centers used in the sampler. Their per-step truncation error is $C e^{-c b_j}$ in the sup link metric. Each step has a fixed Lipschitz constant in that metric and each centered variation is at most $\zeta$. In the actual band the truncated centers use a radius $\le C b_j$ in output units, and there are no exceptional link choices there since these would be inside a component. Iterating over this fixed string costs a margin at most $C_a(1+\max_{l\le j\le l+a} b_j)$ at level $l$, including the factors of two for pulling back the radii. Take $K_2$ large enough. The lift of a root gauge to the next input cell commutes with the centers. One can therefore make each comparison in the tree frame, transporting the earlier comparison by the restored vertex gauges. Face amplitudes are unchanged. Small fixed $\zeta$ and large $b_l$ give the assertion on the desired band. None of these estimates requires a contraction on configurations with arbitrary marks.

For precision in choosing constants, take $h$ the least integer with
$$
                         2^h\ge K_3 m^3 L.                           \tag{4}
$$
For fixed $K_3$ and all large $m$ one has $c L\le b_l\le C L$ by the bounds on $x_i$, with $c,C$ independent of $K_3$ once $m$ exceeds it. We may first use these bounds to choose $K_2$, then choose $K_3$, then the overall minimum $m$. Use centers at spacing between $5W$ and $10W$ away from the wrap with gaps of at least $2W$ from the wrap. We can increase $K_2$ to leave any fixed extra margins. This gives at least $c 2^h T/W$ candidates. For the first $a$ projections the $J_r$ at different candidates are disjoint for large $m$.

## 3. The records already present at the terminal level

At the terminal level let $J$ be total retained grade. We have on each ring
$$
                       \Pr\{J>C_4 m^3 T\}\le e^{-m^3 T}.              \tag{5}
$$
To prove it, remove the common $K_k$ and insert $e^{s_0 J}$ in the total integral, for a fixed positive $s_0$ smaller than the available grade exponent. The sum over families with product majorants is bounded by $\exp(C m^3 T)$ by (5) of the main flow, even after this insertion. Each family determines its marks and record kernels integrate to their masses. The leading price is nonnegative on the invariant, and the ordinary corrections, optional factors and extended error together cost at most $\exp(C m^3 T)$. A lower bound $\exp(-C m^3 T)$ for the integral without the insertion follows from the empty family and caps of fixed sufficiently small radius about identity on all links. All such fields satisfy $I_k$ without marks. The terminal parameter is bounded above. Exponential Markov gives (5).

The records determine all descendant labels of these terminal labels down to level $l$. At a given lower level their total grade is at most $J$ by the grade assignment. Each grade-$j$ footprint there can be covered by $j$ balls of radius $C_\infty b_i$. In counting the number of **time positions** they hit, the spatial positions need no extra factor. For $r\le a$ each such ball at level $l+r$ meets at most $C_a(1+b_{l+r}/W)$ of the projected time intervals, by the chosen spacing. On (5)'s good event for both rings discard every candidate with such a hit at any of these $a+1$ levels. This removes at most $C_5 m^3 T$ candidates. By (4) with sufficiently large $K_3$ there remain at least half the original list. In particular it is unnecessary to clear the entire projection of a terminal footprint down a factor $2^h$. We use its actual nested records, including the fact that each generation covers at most its total grade in balls.

## 4. Previously unexposed components

Generate the reverse steps one at a time, with $r=h,h-1,\ldots,1$. Given the extended output and the candidate list so far, discard candidates hit by **new free** footprints at level $l+r$ on their $J_r$, in either ring. This rule also applies for $r>a$. A descendant of such a footprint can only have cells projecting inside it. Thus any resulting retained label at a level $l,\ldots,l+a$ hitting the windows is accounted for either by §3 or by one of these discards. In a surviving window during the last $a$ steps there are no permanent pins from retained labels and no new pins from free entries. This statement follows inductively from the record construction, irrespective of whether the family between the terminal and the last $a$ levels is sparse.

For each ring the conditional occupancy probabilities are at most the $t_C$ in (3) of the extended flow. They are bounded even given all other entries with their full records, after integrating the compact complement. Expose entries in order, using an independent uniform random number at each entry for the conditional decision and further randomness for the conditional record. Each occupied set is included in the set of successes of independent Bernoulli trials of probabilities $t_C$. This is a conditional coupling at the current step. The list from preceding steps is fixed at this point. In the two rings use independent trials. For each candidate the probability of no Bernoulli hit is at least
$$
        p_r=\exp[-C M^3 2^{-3r}(1+W2^{-r})],                         \tag{6}
$$
by (3), the incident sum bound and $1-z\ge e^{-2z}$ for $0\le z\le1/2$.

We quantify the number of successes without assuming that different candidates use disjoint catalogs. If a trial $C$ can hit $n_C$ candidates on the current list, the variance of the number having no Bernoulli hit is at most $\sum_C t_C n_C^2$, counting both rings. One proof is to reveal the independent trials successively and sum the conditional variances of the expectation increments, each bounded by $t_C(1-t_C)n_C^2$. At level $l+r$ an object of grade $j$ can hit at most $C(1+2^r(1+b_{l+r}j)/W)$ candidates, by its diameter bound and the spacing before projection. The count remains valid for overlapping projections and for wrapping objects by using a circular ball about any one point. Summing over sites and grades by (3) of the extended flow gives a variance bound of at most
$$
                            C (1+m)^q T                              \tag{7}
$$
for a fixed $q$. Here $2^h$, $M$, $W$ and $b_{l+r}$ are polynomially bounded in $m$. On a current list of length $N$ the number surviving is therefore at least $Np_r/2$ except with conditional probability at most $4C (1+m)^q T/(Np_r)^2$. This argument only uses the domination to lower-bound the number of untouched windows.

## 5. Small displacements and the count

At each of the last $a$ reverse steps, after choosing the free entries and all their records, make an additional discard if the displacement test of §2 fails in either ring. At a candidate that survived the current component test all vectors in its $J_r$ are unpinned. The conditional law of the unpinned complement has the compact density (6) of the compact reference with the measurable tilt $\Delta$ of the local error calculation.

At fixed vectors off the window the probability of the joint displacement test there is at least
$$
                 \exp[-C(1+b_{l+r-1}) |J_r|]\ge e^{-C P}.             \tag{8}
$$
Indeed from the bounded gradient at zero and the uniform absolute Hessian rows the regular potential costs at most $C b_{l+r-1}$ in oscillation per varying vector, even at arbitrary pins in the compact balls. Single-site weights $\chi$ are one on a fixed inner ball in the unscaled argument. Choose the allowed ball within it, reducing $\zeta$ if necessary. Its relative Lebesgue volume in the original ball is a fixed positive constant. The entire tilt change is at most twice the sum of its incident suprema, bounded by $C|J_r|$ by (5) of the extended flow. The same estimates in both rings prove (8). They require no control of record probabilities after the records have been fixed.

The windows at these levels are disjoint. The conditional lower bound given all exterior vectors implies the same bound given the outcomes at previously exposed windows. Coupling the success indicators in the current list from below by independent Bernoulli trials of probability $e^{-CP}$ gives at least half this proportion of successes except with probability at most $4e^{CP}/N$ on a list of length $N$. The sampling of the actual vectors can use the corresponding conditional law after each decision. The procedure filters a list under the actual reverse joint law. It does not reweight that law by imposing success.

The log losses in (6) sum to $O(M^3(1+W))$ over all $h$ steps. The factors of two cost $O(h+a)$ in the log, and (8) costs $O(aP)$. Thus until a failed lower count the list length remains at least $T e^{-C P}$, with rounding absorbed by using sufficiently large $T$. Add the conditional bounds from (7) and (8) and the initial failures of (5). This gives the exceptional probability in §1 with an enlarged $C_2$. Every surviving location satisfies the hypotheses of §2, proving the claim. Its conclusion about levels $l$ alone holds in the two-copy marginal at that level by the exact reverse sampling identity. No statement of independence of the retained labels or of the successive bands in that marginal is needed.

