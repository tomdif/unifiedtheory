# Exact reflected diagonals for Wilson primary words

30 December 2026 (New York) · Conditional proof for review · [Reflected errors](WILSON_REFLECTED_GRID_ERROR.md) · [Use in the spectral test](WILSON_LOOP_DENSITY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. What the issue is

On an ordinary Wilson four-cube, let $A_N$ be a product of true primary insertions at strictly increasing positive physical times in a bounded set. The time gaps and the distance to the reflection plane have positive lower bounds. Time reflection $\Theta$ includes conjugation and the usual label action. Generic convergence of point functions requires distinct projections on **every** coordinate. The pair $(\Theta A_N) A_N$ fails this requirement at every spatial coordinate. Convergence against smeared words gives the right projection, but alone allows an excess norm in the full limiting reflected space.

We prove under the assumptions below that the original point limit holds **uniformly on compact sets of strictly time-ordered positions, including spatial ties**. In particular for positions tending to the continuum word $A$, and any $j\ge0$ fixed,
$$
     \lim_{P\to\infty}\lim_{N\to\infty}
             \mathbb E[(\Theta A_N)\tau_j A_N]
                        =\langle A,e^{-jH} A\rangle.                \tag{1}
$$
Here and below equality of ordered limits means vanishing ordered upper limit of the absolute error, allowing either sign of subsequential error at finite volume. Delays may be rounded. The same result holds for cross terms. Thus the original vector represents the strict word itself in the full reflected completion. No averaging over independently displaced copies is needed in the measurement.

Use the following inputs on the same extraction. All are upstream hypotheses.

* Use the usual positive Wilson transfer, the signed symmetries and translation laws, fixed nested grids $D_h^{-1}\mathbb Z^4$, and fixed labels with the [uniform separated-copy bounds](WILSON_THERMAL_HOLE.md#2-a-uniform-column-estimate-from-time-repetitions) for each fixed number of insertions. In particular use those bounds on arbitrary fine positions with fixed positive time separations. Use the [generic convergence on compacta](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) at arbitrary fine placements away from all coordinate ties, with a smooth noncoincident continuum kernel. This last uniform input is used in §4. For (1) on internally generic fixed embedded grids §3 needs only generic convergence on the union of those grids.
* Use the [adjacent comparison](WILSON_REFLECTED_GRID_ERROR.md#1-setup) for words on sufficiently high embedded grids, including the mixed terms. Thus each fixed grid word can be approximated to arbitrary reflected accuracy by a uniformly bounded fine reading with a common bounded support a positive distance from the plane. Indeed embed its positions at any later fixed level $h$ and take the sampled product there. Its reflected error is at most $\exp(-b_h^{19}/4)$ in norm.
* For §2 use the [local posterior estimate V14](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#2-local-conditional-sampling), the inverse Markov chain, the [calendar T1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#1-the-calendar-and-the-limits) and a bounded final noise density on each fixed grid under the [stated history assumptions](WILSON_BLOCKED_LOOP_READINGS.md#4-rounding-on-a-marginal-with-a-long-range-action). An alternative in §5 uses the momentum estimate in place of §2.

## 2. Compactness of the local reflected unit ball of bounded readings

Take a fixed rectangular box $B$ a positive distance inside positive time. Use the fine reflected seminorm $\|F\|_\theta^2=\mathbb E[(\Theta F)F]$. For every $\epsilon>0$ the set of **all** readings in $B$ of sup norm at most one admits an $\epsilon$-net in this seminorm of cardinality bounded independently of the fine cutoff and volume on their eventual tails. This concerns the image of the sup norm ball, with no assertion about the whole unit ball of a Hilbert space.

To see it, approximate the joint law on $B$ and its reflection by two separate reverse channels applied to the true joint restrictions of $U_h$ in two slightly enlarged boxes. Keep their enlargement below a fixed fraction of the separating distance. With $h$ fixed and $N>h$, one may take the total variation error
$$
               \delta_h\le C_B\exp(-c_B D_h/b_h^{80}).              \tag{2}
$$
In fact repeat [the telescoping comparison](WILSON_BLOCKED_LOOP_READINGS.md#2-recovering-the-fine-quotient-records) with $u=D_{i-1}/D_h$ at step $i>h$ and radius $\lfloor c_B D_h\sqrt u\rfloor$ in level $i-1$ steps. In physical units the radius sum is bounded by $c_B\sum_{k\ge0}3^{-k/2}$ plus vanishing rounding and projection costs. Choose $c_B$ small. The two neighborhoods satisfy the required separations for all large $h$. The calendar gives $b_i^{80}\le C b_h^{80}u^{1/4}$. At each replacement from the finest level downwards the coarser marginal is still the true one. The errors are at most
$$
       C_B(1+D_h u)^{C_B}\exp(-c'_B D_h u^{1/4}/b_h^{80}).
$$
Geometric growth of $u$ and $b_h=O(1+\log D_h)$ give (2) with decreased exponent. The argument is local, so no positive power of the period enters the prefactor.

Each region now has at most $C_B D_h^4$ coarse links. Their joint density $k$ against the two product probability Haar measures satisfies $\|k\|_2\le H_h$ for a finite constant independent of the fine cutoff and volume. For example the [last-noise bound](WILSON_BLOCKED_LOOP_READINGS.md#4-rounding-on-a-marginal-with-a-long-range-action) gives $\log H_h\le C_B D_h^4\log(2+b_{h+1})$ with enlarged constants. Regard $k$ as an integral operator $K$ from right Haar space to left Haar space. For arbitrary $F,G$ in the unit ball write $l_F,r_G$ for the channel averages of the reflected and original readings, taking the conjugation in the first inner product slot. Both have $L^2$ norm at most one. Then
$$
     |\langle F,G\rangle_\theta-\langle l_F,K r_G\rangle|
                         \le 2\delta_h .                            \tag{3}
$$
No equality between the two channels or positivity of $K$ is required.

Truncate $K$ to its first $m$ singular terms. The omitted operator norm is at most $H_h/\sqrt{m+1}$. If two readings have projections of their $r$ functions onto the first $m$ right singular vectors at distance at most $\eta$, applying (3) to the difference gives
$$
     \|F-G\|_\theta^2\le
         8\delta_h +4H_h/\sqrt{m+1}+2H_h\eta .                     \tag{4}
$$
Choose $h$, then $m$, then $\eta$ to make this smaller than $\epsilon^2$. A finite net of the complex Euclidean unit ball of dimension $m$ with cells of diameter $\eta$ now works, choosing one actual reading from each occupied cell. This proves the uniform cardinality bound even when the singular vectors depend on the mesh and volume.

## 3. Recovering the diagonal without using it as input

Let $A$ be a strict word on a fixed embedded grid, with distinct projections **within the word** in each spatial coordinate. Consider any ordered subsequential limit $a$ of $\|A_N\|_\theta^2$, finite by separation. For arbitrarily many spatial translates $x_1,\ldots,x_k$ in an arbitrarily small ball choose points of the union of the grids so that every two translated lists have disjoint projections on each spatial axis. At each step only finitely many forbidden planes arise. The individual squared norms all have limit $a$. For $i\ne j$ generic convergence gives the exact limit
$$
 \|\tau_{x_i} A_N-\tau_{x_j} A_N\|_\theta^2
       \longrightarrow
       2(a-\|A\|^2)+\|\tau_{x_i}A-\tau_{x_j}A\|^2 .                \tag{5}
$$
Here $\tau_x$ in this paragraph denotes spatial translation. Taking two arbitrarily close translates shows $a\ge\|A\|^2$. If the inequality were strict, set $\Delta=a-\|A\|^2>0$. Every such list would eventually be separated by at least $\sqrt\Delta$ in the fine reflected norm along the chosen limits. But each $A_N$ has an approximation of error $<\sqrt\Delta/8$ with a fixed sup bound. Translate this **same fine reading** to each $x_i$, which preserves the norm. The translated approximations fit in one common enlarged box. After scaling by the sup bound they contradict (4) for large enough $k$. The approximation level and covering number are chosen before $k$, and the translations need only be exact on the fine grids eventually. They need not preserve the intermediate sampler.

Thus $a=\|A\|^2$. The same argument at reflected planes with a fixed extra embedded delay works as well. Equivalently, the equality at zero delay and the [smearing projection](WILSON_LOCAL_PROJECTION.md#2-embedding-by-strict-smearing) identify the whole vector. Its inner products with all strict smearings are those of $A$ by [the generic pairing argument](WILSON_LOCAL_PROJECTION.md#5-convergence-of-the-primary-approximations-on-a-fixed-box), and equality of norms makes the perpendicular component zero.

## 4. Moving a prefix to remove all remaining coordinate ties

We first need two continuity estimates for a single internally generic word $A$ as in §3. All upper limits here are ordered and the constants can be chosen uniformly on compact families with fixed positive time margins and fixed labels.

* **Space.** For any bounded sequence of fine spatial displacements $x_N\to x$, the norm of $\tau_{x_N}A_N-A_N$ tends to $\|\tau_x A-A\|$. For a generic cross displacement this follows by the equality at the diagonal and generic convergence. In the other cases compare with a nearby displacement $y$ for which both $y$ and $y-x$ give generic cross terms with $A$. The norm of $\tau_{x_N}A_N-\tau_{y_N}A_N$ tends to $\|\tau_{x}A-\tau_{y}A\|$ by translation invariance, where $y_N$ rounds $y$. Apply the triangle inequality in both directions and send $y$ to $x$. Smoothness of the continuum Gram kernel bounds the latter translation difference at the origin by $C|x|$ in norm, by a second-order difference of the squared norm. This gives the same ordered upper bound for all $|x_N|\le r$ with $Cr$ on the right, by subsequence compactness.
* **Time.** With fixed padding on both sides of the insertions, the [positive thermal expansion](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) gives the squared norm of a simultaneous time change $s_N$ as $\int |e^{-s_N E}-1|^2\,d\nu_N(E)$ in the zero-delay measure of the original word. Both signs of $E$ are retained. Take $a_N$ tending to a small positive $a$ by fine rounding. The two moments $\int e^{\pm 2a_N E}d\nu_N$ are the reflected squared norms at the two shifted positions, uniformly bounded by the separated-copy input. For $|s_N|\le a_N/2$, use $|e^{-s_N E}-1|\le |s_N E|e^{a_N|E|/2}$ and $\sup_{v\ge0}v^2 e^{-a_N v}=4/(e a_N)^2$. This gives an upper bound $C|s_N|$ in norm with the same uniformity. Free ticks of padding avoid kernel contributions. This estimate needs no position convergence.

For a joint displacement split space and time using spatial isometry. The bounds also hold for conjugate reflected labels. They apply to any fixed **finite** collection of registered words, with the constants above independent of the size of the collection. We take the limits for each collection before changing the grid.

Now take any tuple of fine positions $z_1,\ldots,z_k$ in a compact set of strictly increasing times. At fixed large $h$ choose nearby positions $z'_i$ of grid $h$ with distinct projections across all points in each axis, at distance at most $C_k/D_h$. At most $k-1$ previously used grid coordinates must be avoided per choice. Define $e_i=z'_i-z_i$, $e_{k+1}=0$. In order $j=1,\ldots,k$ translate the first $j$ points by
$$
                            e_j-e_{j+1}.                            \tag{6}
$$
Just before step $j$, every point $i\le j$ is at $z'_i-e_j$. This follows by telescoping from the step at which it first moved. The remaining points are still at their original positions. At the end all positions are $z'_i$. The last translation of the entire tuple changes no expectation.

For $j<k$ compare the two expectations by reflection Cauchy–Schwarz in a plane between times $j$ and $j+1$. Translate both configurations by $e_j$ first, so the earlier prefix is precisely on the grid before the change. Put the plane at a grid time near the middle of the gap, with a uniform positive margin. After reflection the earlier group is an internally generic positive-time word on the grid. Its change of sign in the time displacement is harmless. The later group can have ties or be off the grid. Its reflected norm is bounded by the uniform separation estimate because its internal times and reflection margin remain separated. The difference of the expectations is thus bounded in ordered upper limit by $C/D_h$ using the two continuity bounds on the prefix. At fixed $h$ all possible registered prefixes and planes lie in one finite set. The argument permits arbitrary changes of the original fine positions, the rounding choices and the later groups.

Sum over the fixed number of steps. The final positions use generic convergence on a finite grid. Continuum smoothness controls the change back to the original tuple there. Sending $h\to\infty$ proves the asserted uniform convergence. The proof uses time separation, so it does not treat actual coincident fields or contact terms.

## 5. An alternative using the momentum bound

With the [one-reference pressure and transfer estimates](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes), the following shorter route to §3 is useful. For a fixed registered word $A_N$ subtract a small common embedded time $a>0$ without leaving the positive half. Call the result $B_N$. The reflected norm of $B_N$ is uniformly bounded. For every $\epsilon>0$ it is within $\epsilon$ of a fixed-sup-bound approximation by the adjacent comparison. At any finite cutoff the map from a padded word to the weighted transfer matrix entries defining [the thermal measure](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) is linear on a common slab. Restricting those entries to a Borel energy-momentum set is a contraction in the reflected norm. Thus on $E\le v$, $\|p\|_\infty\ge k>v\ge0$, the upper limiting square root of the measure for $B_N$ is at most $\epsilon$ by the bounded momentum estimate applied to the approximation. Let $\epsilon\to0$.

Returning from $B_N$ to $A_N$ multiplies the measure by $e^{-2aE}$. Large positive energies now have exponentially small tails. The negative tail is controlled by the bounded norm after an additional fixed positive translation. Negative energies bounded away from zero disappear by taking arbitrarily large fixed positive translations, using the delay-independent separated estimates. Hence the positive measures for $A_N$ are tight jointly in energy and momentum. On their compact parts [generic convergence on spectral tests](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) already identifies the continuum limit for an internally generic word. Tightness recovers the entire norm and hence (5) with zero excess. This alternative uses no inverse-channel rank bound.

In either proof the conclusion is about the true primary words. An arbitrary other bounded measurement in the same box may still have a component perpendicular to their span. The [matched loop estimate](WILSON_LOOP_DENSITY.md) quantifies that distinction.
