# Can causal growth select a smooth spacetime?

18 December 2026 · Follow-up to [Smooth sectors and clocks](SMOOTH_SECTORS.md)

**Answer for the existing dynamics.** The canonical harmonic Born law fails the ordinary control as well as the exotic target. The proposed bounded-contrast repair also misses ordinary compact time slabs in the literal growing-order interpretation. Neither gives a physical explanation of smooth-sector selection.

**A narrower positive result.** An obstruction imposed by the knot-bar four-sphere can be detected by counting events in three nested causal regions. I built a new sequential law using those counts and a separate past-size cap. It admits high-probability samples of a specified ordinary reference geometry in its finite support and rules out faithful dense samples of a class of discontinuous Morse histories in the limit. The reference sampling probability is **not** the probability that the new growth law produces that geometry.

**A clock consequence.** If an order and a macroscopic initial part both have round-slab geometry, the duration of the earlier slab is fixed by its fraction of the births. In particular one cannot interpret every rank as a finer approximation to the same fixed round slab. Section 5 states exactly how little information about the earlier order is needed.

## 1 · What the current and proposed growth laws already decide

The [existing full-support theorem](UnifiedTheory/Audit/KFCausalSetHarmonicBornAllRankSupport.lean) makes every finite legal growth path Born-positive. A finite observation with just one such realization cannot be exactly excluded in the recorded, diagonal path measure. This says nothing about cancellation in an unrecorded coherent sum. The [analytic chain-collapse argument](HARMONIC_BORN_EVENTUAL_CHAIN_COLLAPSE.md) shows that almost surely after a finite rank every birth lies above the entire parent. Its full stochastic proof is not formalized here. A finite-density spacelike pair of open sets survives in an ordinary smooth slab. Thus [faithful causal and volume reconstruction fails](EMERGENCE_SUPPORT_AND_GAUGE_COMPACTNESS.md) even before choosing a smooth structure.

### A stronger obstruction for the alternative law

At parent size $n$, let $j$ be the number of ancestors of the new maximal event. In the [bounded-contrast family](CAUSAL_CUT_CONTRAST_BOUND.md) every cut $0,\ldots,n$ has weight between 1 and $A$ after common rescaling. Adaptation to the old order is allowed. A specified set of $k$ cuts has conditional probability at least $k/[A(n+1)]$. This is about ancestor counts, regardless of the probabilities inside each cut.

At a final size $N$, consider parent ranks $\lceil7N/8\rceil$ through $N-1$. At every such rank the conditional probability of $j\ge \lceil3N/4\rceil$ is at least $p=1/(8A)$. The old past of a maximal birth never grows. Among these $M=\lfloor N/8\rfloor$ ranks the probability of fewer than $pM/2$ such events is at most $\exp(-pM/8)$. For example, iterate the conditional bound on the moment of $e^{-X}$ for each indicator $X$, then apply Markov's inequality. Independence is unnecessary.

In the unit round slab $[0,T]\times S^3$ with $T\le\pi$, no point sees more than half the total volume in its past. Under volume-faithful sampling, even allowing $o(N^2)$ errors in causal comparisons, the fraction of events seeing at least three quarters must tend to zero. This contradicts the preceding bound for **every fixed finite contrast**, including $A=81$. The mean ordering fraction alone missed this obstruction.

The same argument works for any fixed upper past fraction $1-\delta<1$, using ranks after $(1-\delta/4)N$ and a cut at $(1-\delta/2)N$. For a compact outgoing spacelike collar there are two separated positive-volume patches very near the end with no common future in the slab. Every event misses at least one. This argument assumes a time-directed collar with finite cone speed and no excursions back through earlier times.

## 2 · From a forced handle to a countable test

Take the companion preprint's [Theorem 1.1(2)](https://raw.githubusercontent.com/openai/math/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf#page=2) as a geometric input. Insert its homotopy sphere $Z$ in the interior of $S^3\times[0,1]$. A Morse time function regular on the two collars extends over caps by adding only a minimum and maximum. Thus an index-1 and an index-3 critical point are compulsory in the slab. The relative Euler count gives at least four critical points as [previously explained](SMOOTH_SECTORS.md).

For the usual Morse spacetime construction with critical points excised and distinct critical values, index 1 entails a discontinuous past. See [Dowker, Garcia and Surya, Lemma 2 and proof](https://arxiv.org/pdf/gr-qc/9910034#page=13), and [García-Heveling, Theorem 2(i)](https://arxiv.org/pdf/2202.09833#page=4). Only this implication is used. The converse has a [counterexample at index 2](https://arxiv.org/abs/2402.16571). Exoticity, discontinuity and an experimental detection of either are different claims.

For strict chronological order and $x\prec y\prec z$, write $P(v)$ for the strict past and $I(v,w)$ for the open interval. Use a finite regular spacetime volume $\mu$ with full support on the regular part. Define

$$
 A=\mu(P(y)\setminus P(x)),\quad B=\mu(I(y,z)),\quad
 D=\mu(I(x,z)\setminus I(y,z)),\quad M=\mu(P(z)).
$$

A newly received piece of the past increases $A$. The later region still available to both observers has volume $B$. The portion of the earlier observer's region that disappears is $D$. All four regions lie in $P(z)$. A local test for balanced changes is

$$
                         AB\le 4MD. \tag{1}
$$

**Why the forced index-1 geometry fails every finite constant.** The cited proof supplies a regular boundary point $q$ of the outgoing region and an incoming point $s$ in the other component, with $s\notin P(q)$ and an open neighborhood of $s$ chronologically before every point in $I^+(q)$. Take a smaller open set $U$ in that neighborhood strictly to the future of $s$. No point of $U$ is before $q$. For $x\prec q\prec y$, $U\subset P(y)\setminus P(x)$.

Choose $z$ timelike after $q$ in a small causally convex normal neighborhood of $q$ in the regular part. As $x,y$ approach $q$ on a local timelike curve, $B\to\mu(I(q,z))>0$ and $D\to0$. This uses local smooth volume, causal convexity and the zero volume of the regular light cone. The distant discontinuity cannot affect this short forward interval. Meanwhile $A\ge\mu(U)>0$ and $M$ is bounded. Equation (1) fails by a fixed margin for suitable probes. The time reverse gives a dual test for index 3. The growth rule needs only the index-1 direction here.

**Sampling matters.** The three probes can be thickened to open boxes. Pick the earlier and later boxes strictly to either side of $q$. They keep the same $U$ and keep a common positive-volume subdiamond in $I(y,z)$. Slightly enlarging the local outside interval and shrinking the inside one bounds all losses by a fixed small measurable set. Choosing fixed boxes before refinement gives positive fractions of triples with a violation. Independent volume samples occupy the boxes and estimate these bounds with probability tending to one. The argument also tolerates $o(N^2)$ pair edits. All but $o(N)$ vertices have $o(N)$ incident errors and only $o(N^3)$ triples have a corrupted mutual comparison. Choose an intact triple with three such good endpoints. The counts change by $o(N)$, so a macroscopic violation survives. This excludes the stated Morse realizations, with no claim about all singular metrics, all possible readouts, or every exotic sphere.

## 3 · A regular reference that passes

Use the metric $-dt^2+d\Omega_3^2$. Time is measured in units of the spatial radius and spatial volume is normalized to one. For $0\le t\le\pi$ the volume of a ball of radius $t$ and the spacetime past volume at time $t$ are

$$
g(t)=\frac{t-\sin t\cos t}{\pi},\qquad V(t)=\int_0^t g(v)\,dv
=\frac{t^2-\sin^2 t}{2\pi}.
$$

For $t\ge\pi$, $g(t)=1$ and $V(t)=t-\pi/2$. In particular the mean proportion of earlier events in the past of a new point at time $t$ is $V(t)/t\le1/2$ for $t\le\pi$.

Here is a direct derivation of (1). Write $s=t_y-t_x$, $h=t_z-t_y$ and $r=d(y,z)$ for spatial distance. The past gain satisfies

$$
A\le s g(t_z)\le 4s V(t_z)/t_z.
$$

Indeed $g(\lambda t)\ge\lambda^3g(t)$ for $0\le\lambda\le1$, by integrating the squared sine in spherical polar coordinates. This gives $V(t)\ge t g(t)/4$.

For an interval of duration $h$ and separation $r<h\le\pi$, put $q=h-r$ and $a(r)=1-r\cot r$ with $a(0)=0$. The interval volume is

$$
2\pi W(h,r)=q^2/2-(1-\cos q)+a(r)(1-\cos q)+r(q-\sin q).
$$

To verify this, for a spatial point at distances $u,v$ from the two centers integrate the available time $(h-u-v)_+$. The normalized joint density in $u+v,u-v$ is $[\cos(u-v)-\cos(u+v)]/(4\pi\sin r)$, with $r\le u+v\le 2\pi-r$ and $|u-v|\le r$. This follows by polar coordinates and the spherical cosine law. The integral for $r=0$ is the continuous limit.

At fixed $q$, $r a'(r)-a(r)=r^2/\sin^2 r-1\ge0$ and $q(q-\sin q)\ge q^2/2-(1-\cos q)$ by integration. Thus $h\,dW/dh\ge W$ along fixed $q$, so $W(h+s,r+s)\ge(1+s/h)W(h,r)$. At fixed duration volume decreases with spatial separation. On each time slice reflect across the bisector of the two candidate second centers. Lost points on the far side inject into gained points on the near side, which is also the side of the first center. Since $d(x,z)\le r+s$, we obtain $D\ge s B/h$. This and $h\le t_z$ prove (1).

The interval argument extends to longer round slabs as well. The formula holds while $h\le2\pi-r$. Beyond that all spatial points contribute and $W=h-\pi$. Continue along $r+s$ up to $\pi$ and then at fixed separation $\pi$. The ratio $W/h$ remains nondecreasing, and the past bound remains true by saturation of $g$. **The one-half past cap used below is the part specific to short slabs.**

## 4 · The added birth law

For a parent with $n$ events and a proposed downward-closed precursor $P(z)$ of size $k$, put $L=1+\lfloor\log_2(8192(n+1)^4)\rfloor$. This choice controls a union bound and is not a physical constant.

1. **Short-slab calibration.** Require $(2k-n)_+^2\le 2nL$. This removes every sufficiently late birth above the whole parent. Summing the bound on $k$ implies the final fraction of related pairs is at most $1/2+o(1)$.
2. **Forward-jump test.** For every comparable $x\prec y$ in $P(z)$ remove the probes $x,y$ before counting. The remaining $m=k-2$ points give counts $a,b,d$ for the regions $A,B,D$ of §2. Define
   $$
   \ell(j)=
   \begin{cases}0&j\le L,\\
   \max(0,j+L-\lfloor\sqrt{4jL}\rfloor-1)&j>L,\end{cases}
   \quad
   u(j)=j+L+\lfloor\sqrt{4jL}\rfloor+1.
   $$
   Require $\ell(a)\ell(b)\le 4m\,u(d)$. These integer bounds round outward.
3. **Local normalization.** An unlabeled child is kept if some precursor in its transition fiber passes. Retain its original harmonic Born probability and divide by the retained total. All other children get zero. The empty past always passes and has positive original mass. This produces an honest transition kernel at every parent without a final horizon. The [Lean implementation](UnifiedTheory/Audit/CausalSmoothSelection.lean) uses a coherent scalar lift of the new probabilities. Original phases need not survive this lift.

An old event's past and intervals ending at it are frozen under maximal birth. Every accepted path can be realized by choosing a passing embedding at each step and transporting the previous labels by the relevant isomorphism. Thus a violation at an anchor survives all subsequent growth at its own rank. For a finite sample size $N$ the largest budget at any birth is $O(\log N)$. A strict macroscopic jump violation survives whichever natural labeling was chosen, because for counts of size at most $N$ the rounding changes each by $O(\sqrt{N\log N}+\log N)$. This argument does not require the different labelings to have equal probabilities. The resulting kernel has not been shown to obey [Rideout–Sorkin discrete general covariance or Bell causality](https://arxiv.org/abs/gr-qc/9904062).

### Keeping an ordinary control with a finite error budget

Take $N$ independent uniform events in the ordinary product with $T\le\pi$ and expose them chronologically. Conditional on the next point $z$ and its time rank, the earlier unordered sample has the law of independent uniform points below its time. The cap fails with probability at most $e^{-L}$ by Hoeffding's bound. Give those earlier points auxiliary exchangeable labels. Conditional on any two probes in the past of $z$ and on $m$, the other $m$ points in that past are uniform there. Each count has a binomial marginal with means $mA/M,mB/M,mD/M$. Their dependence on each other does not matter.

For a binomial count with mean $\lambda$, each required one-sided confidence error has probability at most $e^{-L}$. Indeed the [Chernoff exponential bound](https://courses.cs.washington.edu/courses/cse312/22au/slides/Lecture-21-chernoff-bounds-A.pdf) has exponent at least $j\log(j/\lambda)-j+\lambda\ge(\sqrt{j}-\sqrt{\lambda})^2$. The latter inequality follows from $v\log v-v+1\ge0$ applied to $v=\sqrt{j/\lambda}$, with endpoints by continuity. The lower and upper estimates enclose the appropriate means whenever these deviations do not occur. Equation (1) then guarantees a pass. The case $m=0$ passes directly.

The probability of **any** false rejection through the entire sample is at most

$$
\sum_{n\ge0}\frac{1+3n(n-1)}{8192(n+1)^4}
\le\frac{3\pi^2}{6\cdot8192}<0.000603.
$$

For every fixed $N$ at least 99.93% of these reference samples therefore have a positive-probability path under the added law. This is a statement about support under a reference experiment. It gives no lower bound on the **total Born mass of round histories**. A different sample is allowed for each $N$.

The proof still works for longer round slabs if the cap is removed and only step 2 is used. That variant allows an all-chain history. The formalized kernel uses both conditions.

### How much the cap costs the alternative cut law

Let $k_n=\min(n,\lfloor(n+\sqrt{2nL})/2\rfloor)$. Even maximizing the conditional probability of passing the cap at every step in the bounded-contrast family gives at most

$$
\prod_{n=0}^{N-1}\frac{A(k_n+1)}{A(k_n+1)+n-k_n}.
$$

This follows by weighting all passing cuts at $A$ and all others at 1. At 10,000 births the base-10 logarithms are approximately $-2227.83$ for neutral insertion and $-36.15$ at contrast 81. This calculation is about the extra cap, separate from the cap-independent compact-slab obstruction in §1.

## 5 · A conditional clock theorem for nested histories

**Claim.** Suppose an $N$-event maximal-growth history is faithfully represented in the round slab of duration $T>0$ in sphere-radius units. Assume empirical volume converges weakly to uniform volume and the order differs from chronological order on $o(N^2)$ pairs. A prefix of size $\rho N+o(N)$, $0<\rho<1$, need only reproduce the **distribution of past fractions** of a round slab of duration $S>0$ in its own radius units. Then

$$
\boxed{S=\rho T.}
$$

Moreover the prefix differs from the flat cut $t\le\rho T$ on $o(N)$ events. No claim is made about the time coordinate of an individual event or equality of the two physical radii. Requiring the same fixed duration at two macroscopic ranks is inconsistent with these assumptions.

**Step 1. The prefix becomes a past region.** Normalize prefix and remaining counting measures by $N$. On any convergent subsequence write their limits as $\nu$ and $\mu-\nu$, with $\mu=dt\,d\sigma/T$ and $\sigma$ normalized spatial volume. Subsequences exist by [weak compactness on a compact metric space](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Prokhorov.html). A point in the support of $\mu-\nu$ cannot be timelike before a point in the support of $\nu$. Open boxes about such a pair would give a positive density of erroneous comparisons, since every prefix is a downset.

The chronological past of the support of $\nu$ is a subgraph with a 1-Lipschitz height
$$
 h(w)=\max\big(0,\ \sup_{(t,v)\in\mathrm{supp}\,\nu}\{t-d(w,v)\}\big).
$$
The remaining measure vanishes below that graph and the prefix measure vanishes above it. The graph has product volume zero. Therefore $\nu$ is just uniform volume restricted to this subgraph, including the possibility of a patch with $h=0$.

**Step 2. Frozen counts determine the early-time profile.** In the large slab, a point at time $t$ has past fraction $V(t)/T$. Empirical past volumes converge uniformly for exact chronological comparisons. One way to see this is to sandwich past cones by a finite net of cones with slightly earlier and later tips. Their volume differences are uniformly small and their boundaries have zero volume. The $o(N^2)$ comparison errors change the past fractions by $o(1)$ on average. Counts of prefix events cannot acquire new ancestors later. Their limiting past fractions inside the prefix are thus $V(t)/(\rho T)$.

Set $b=\rho T/S$ and $G(r)=\int\min(h(w),r)\,d\sigma(w)$. Matching the two cumulative distributions at the past fraction $V(r)/(\rho T)$ gives, for small $r>0$,

$$
  G(r)=b\,V^{-1}(V(r)/b).
$$

Since $V(r)=r^4/(6\pi)+O(r^6)$, the positive footprint has area $a=\sigma(h>0)=\lim G(r)/r=b^{3/4}$. In particular $b\le1$.

**Step 3. A strict spherical inequality forces the clock.** If $b<1$, put $v=V^{-1}(V(r)/b)>r$. For small positive times $V(t)/t^4$ is strictly decreasing. This follows by scaling the polar integral for $V$ to the unit interval and using strict decrease of $\sin(u)/u$. Thus $V(v)/V(r)<(v/r)^4$, so $v>b^{-1/4}r$. This gives $G(r)=bv>ar$, impossible since $\min(h,r)\le r\,1_{h>0}$. Consequently $b=1$. The full cumulative identity now says $G(r)=\min(r,S)$. In particular $\int h\,d\sigma=S$ and $G(S)=S$, which force $h=S$ almost everywhere. Every subsequence has this same prefix limit. Since the time slice has zero volume, the symmetric difference has $o(N)$ events.

**Independent boundary check.** Put $E(r)=ar-G(r)$. If $0<a<1$, rotating the positive footprint away from itself gives $a(1-a)r^2\le6\pi E(r)$ for $0<r\le\pi$. To see this, identify the [three-sphere with unit quaternions](https://math.stonybrook.edu/~oleg/math/papers-html/h2tail/). The average lost area under a uniform left translation is $a(1-a)$. Factor any such translation into at most $\lceil2\pi/r\rceil$ equal translations with displacement at most $r/2$. Points lost in one step have $0<h\le r/2$ and each contributes at least $r/2$ to the deficit. Sum the losses. The predicted profile instead gives $E(r)=O(r^3)$. The contradiction is another way to obtain $a=1$.

This argument fixes a *macroscopic* clock only after assuming the round geometric limit and its earlier past-count profile. It does not infer spacetime dimension from a poset, establish a continuum limit for the new kernel or identify an absolute unit of time.

## 6 · Measurements and attempts to falsify the rule

[Control script](scripts/causal_smooth_selection.py) · [Raw results](data/causal_smooth_selection.json) · [Saved-geometry script](scripts/causal_smooth_cdt.py) · [All 144 cuts](data/causal_smooth_cdt.json)

**Round interval.** Direct numerical integration of the two-distance density on ten test intervals agreed with the volume formula to $2.5\times10^{-15}$ in absolute units. The all-triples check on 384 events passed 108,923 ordered triples. The statistical rule is conservative at such small sizes. The analytic false-rejection bound carries more information than this pass.

**Adverse control.** Take two disjoint copies of the round slab with the same time range $[0,\pi]$. In one comparison the copies remain disjoint. In another, allow a point on the second sheet to precede a point on the first exactly when the first event of this pair is strictly before a marked relay on its own sheet and the second is strictly after the matching relay on the main sheet. Transitivity is immediate. This gives a discontinuous order without constructing an exotic manifold.

Use three marked probes on the main sheet. The first two straddle an outgoing null boundary at times $t_q\pm1/N$, the last is at $\pi$. The scripts use identical background points and probes for the two-sheet comparisons, plus a one-sheet control. Reported decisions refer to the marked triple. They do not describe an exhaustive search over millions of events.

| Background events | Past gain $a$ | Common interval $b$ | Interval loss $d$ | Relay jump test |
|---:|---:|---:|---:|---|
| 16,384 | 650 | 77 | 0 | Pass |
| 65,536 | 2,374 | 363 | 0 | Pass |
| 262,144 | 9,783 | 1,411 | 0 | Pass |
| 1,048,576 | 39,144 | 5,870 | 0 | Reject |
| 4,194,304 | 156,277 | 22,992 | 0 | Reject |

Both controls passed the marked jump test at every size. All relay probes passed the size cap. These numbers are from fixed seeds. No universal detection threshold is implied.

**An exact finite separation.** In an 8,196-event parent take 2,048 mutually unrelated events plus $x$, then $y$ above all of them, then 2,048 unrelated events above $y$, and 4,098 isolated spectators. A new $z$ takes the entire nonisolated block as ancestors. For the probes $x,y,z$ the counts are $(m,a,b,d)=(4096,2048,2048,0)$. The cap passes, but the lower side of the jump test is 1,898,884 and the upper side 1,097,728. Adding spectators first makes the preceding large birth at $y$ and the births above it pass the cap. For triples ending at those intermediate births the common interval is empty. At $z$ the rule excludes a real transition the original physical graph permits.

**A counterexample to sufficiency.** Alternate a new isolated minimum and a new maximum above all minima to date, leaving the maxima unrelated. This order has height two and no triples. The past cap holds, and the limiting ordering fraction is $1/4$. Its past-fraction distribution has an atom of at least one half at zero. No nondegenerate round slab has this profile. The rule accepts every finite prefix. Nothing here asserts positive probability for that single infinite trajectory.

### A clock test independent of the jump threshold

Generate a round slab of duration $\pi$ and compute strict past sizes from the order. Compare a level prefix $t<\pi/2$ to a tilted downset $t<\pi/2+0.9w_1$, where $w_1$ is a Cartesian coordinate of the unit three-sphere. Check downward closure explicitly. The predicted past-fraction quantile at probability $u$ is $V(uS)/S$. The table reports the maximum absolute error over the empirical midpoint quantiles. Durations are predicted from the observed prefix fraction without fitting the past counts.

| Events | Level, $S=\rho T$ | Level, $S=T$ | Tilted, $S=\rho T$ |
|---:|---:|---:|---:|
| 2,048 | 0.0197 | 0.3438 | 0.3524 |
| 8,192 | 0.0117 | 0.3450 | 0.4202 |
| 16,384 | 0.00512 | 0.34865 | 0.40236 |

A second adversarial cut uses $h=(\pi/2-\theta)_+$ with half the sphere at positive height. Even choosing $S$ to match the leading coefficient, at $r=0.0125$ the actual deficit divided by $r^2$ was 0.31830 versus −0.000122 for the putative round profile. This tests the boundary argument directly.

### What failed in the existing simulator

I unwrapped the [existing link order](cdt_causal_order_4d.py) at all 48 periodic cuts of each saved 3+1 configuration. For each final vertex I counted ancestors by backward propagation along timelike edges. The code verifies that every vertex has a forward and a backward link, and independently checks one terminal vertex per cut by sparse matrix propagation. Because the cap is nondecreasing with parent size, the most permissive possible cap for any event of an $N$-vertex order is $k_{N-1}$.

| Snapshot | Vertices | Largest allowed past | Smallest final past over all cuts and vertices | Cuts with every terminal vertex over the cap |
|---|---:|---:|---:|---:|
| 3,600 | 25,909 | 13,919 | 16,301 | 48 / 48 |
| 4,800 | 25,892 | 13,910 | 16,340 | 48 / 48 |
| 6,000 | 25,947 | 13,939 | 16,779 | 48 / 48 |

No choice of enumeration can repair these cap failures. A completely ordinary slab of duration $2\pi$ also failed the cap with 75,138 ancestors among 100,000 background events at a marked terminal probe, close to the predicted 75%. The saved geometries have no independently established short round aspect ratio. These observations cannot diagnose their smooth structure or refute the simulator. The jump test was not evaluated on those three graphs.

## 7 · Verification and decision

The [Lean module](UnifiedTheory/Audit/CausalSmoothSelection.lean) defines a **separate** transition law. The [25 axiom checks](scripts/CheckCausalSmoothSelection.lean) cover its nonempty allowed set, physical support, normalization, coherent lift, precise finite path and cylinder support, and almost-sure passage at all finite ranks. They also check the explicit count comparison, cut lower bound and conditional algebra in the geometry and clock arguments. Only standard Lean axioms occur. The smooth geometry, limiting argument, concentration bounds, embedding of the example counts in a particular order, and prior analytic collapse theorem have not been formalized.

Reproduce in the UnifiedTheory workspace with Python, NumPy, SciPy and the existing Lean environment.

~~~sh
python3 scripts/causal_smooth_selection.py
python3 scripts/causal_smooth_cdt.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/CausalSmoothSelection.olean UnifiedTheory/Audit/CausalSmoothSelection.lean
lake env lean scripts/CheckCausalSmoothSelection.lean
~~~

**Decision.** Keep the forward-jump inequality as a test of the candidate continuum histories. Keep the one-half cap confined to its calibrated short-slab experiment. The actual open question is whether a microscopic action makes the surviving geometries typical. The experiment that would address that is a probability bound on simultaneous past-volume profiles at several nested ranks under a candidate growth kernel. The two-layer counterexample shows why counting accepted histories or checking the mean ordering fraction cannot establish that result.
