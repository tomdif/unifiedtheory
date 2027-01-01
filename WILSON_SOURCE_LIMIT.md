# A quadratic source bound for Wilson orientation differences

[Pressure and correlation tails](WILSON_SOURCE_FURTHER.md) · [Source response](WILSON_SOURCE_RIGIDITY.md) · [Local pressure argument](WILSON_LOCAL_PRESSURE.md) · [Odd readings](WILSON_ODD_UPPER.md) · [Checks](scripts/wilson_source_limit.py) · [Record](data/wilson_source_limit.json)

A diagonal Wilson transfer converts a difference of two orientations to an alternating source. The alternating source admits arbitrarily high finite differences. We use this to prove an **upper bound** for real source integrals, including for readings even under every ordinary coordinate reflection. Only the fully symmetric part under signed coordinate permutations can retain the quadratic low-energy coefficient.

## 1. Scope and result

Use ordinary four-dimensional isotropic $SU(2)$ Wilson cubes, with the one-reference pressure assumption, the diagonal transfers and the analytic translation estimates of [the local pressure proof, §2](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm). All auxiliary tori use the actual bare coefficient. Take mesh limits at fixed physical period $P$, then let $P$ tend to infinity. The spectral conclusion uses the [coordinate momentum estimate](WILSON_MOMENTUM_UPPER.md). No rotation symmetry beyond the lattice symmetries is required.

Let $\mathcal S$ average over all signed permutations of the four coordinates about the center of a cube, with link reversal on reversed axes. Fix a physical side $a>0$ and center the supporting cube at a lattice site. Let $b=2a$ be the physical grid step. On any fixed finite set $I\subset\mathbb Z^4$ use real readings $F_z$ in this cube with $|F_z|\le1$ and $\mathcal S F_z=0$, translated to their respective sites. They can differ and vary with the cutoff and the reference volume. For arbitrary fixed real coefficients $h_z$,
$$
 \boxed{\displaystyle
 \limsup_{P\to\infty}\limsup_D
 \log\mathbb E_{P,D}\exp\!\left(\sum_{z\in I}h_z\tau_{bz} F_z\right)
                         \le C\sum_{z\in I} h_z^2.}                \tag{1}
$$
The constant can depend on $a$ and the reference bounds. It is independent of $I$ and the readings. The mean is zero by symmetry. In particular this applies to the difference of two reflected averages of normalized loop traces in the $13$ and $23$ planes, related by the $12$ exchange and divided by two.

For a single such reading $F$ put $W_l=\sum_{z\in\{0,\ldots,l-1\}^4}\tau_{bz}F$ and use the ordered upper limit in
$$
      p_l(h)=l^{-4}\limsup\log(\mathbb E e^{hW_l}\,\mathbb E e^{-hW_l}).
$$
Then $p_l(h)\le2Ch^2$. In every ordinary time direction the limiting reflected measure, including any static contribution, satisfies
$$
           \boxed{\displaystyle
          \nu_F\{0\le E\le v\}\le C'(av)^4\qquad(v>0).}            \tag{2}
$$
All conclusions concern the unmodified Wilson measure. The proof uses the action in the transfer comparisons. The ordinary periodic cube closes a diagonal clock with a shift, so a direct appeal to diagonal reflection positivity on that cube would need further justification.

## 2. Reduction to repeated cells

It suffices to prove (1) separately for the following two types, with the same type of symmetry at all occupied sites.

* A definite parity under the four coordinate reflections, with at least one negative sign. Fix the four signs for this comparison.
* Even under all four coordinate reflections, odd under the transposition of axes 1 and 2, or a fixed relabeling of these axes.

Indeed split into the sixteen coordinate parities by averaging with their characters. Each piece has sup norm at most one. If $A$ is the all-even part, then its permutation average vanishes. Write $A$ as the average of $A-\pi A$ over permutations $\pi$. Factor each permutation into transpositions and telescope from the left. Each term is $G-\sigma G$ for a permuted all-even reading $G$ and a transposition $\sigma$. Divide by two for a unit bound. Ordinary Hölder over this fixed finite decomposition gives (1) with a changed constant. In the two cases separately it is enough to treat small $|h_z|$. In fact the one-cell log cost is at most $|h_z|$ for large coefficients, which suffices there.

Write $s=PD\in4\mathbb N$ for the tick period. Work with bulk-subtracted integrals $Z$ throughout. On ordinary cubes of large physical side $P$ the unmarked log integral lies between zero and $O(1+P^3)$ in the mesh upper limit by [D58](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/tiles.md). The same bound holds for comparable rectangles.

Fix a sufficiently large integer $J$ divisible by four, depending only on the geometry and reference. A dyadic truncation $R$ is fixed through both Wilson limits. Take $m=JT$ with $T$ a multiple of $8R$, choosing $m$ nearest to $P/b$ among such choices. Put
$$
        B=256\lfloor s/(256m)\rfloor,\qquad n=mB,\qquad L=JB.
$$
These three lengths count ticks. The physical spacing $B/D$ tends to $P/m$ at fixed $P$, then to $b$. Thus $n/D$ tends to $P$ at fixed $P$. Only sufficiently large $P$ are used.

**Rounding the observed grid.** We can replace the original step rounded from $bD$ by $B$. Change one coordinate at a time, translating whole layers of marks. There are a fixed number $k$ of occupied layers of width $a$ up to vanishing rounding, at integer multiples of the spacing. In this ordinary reading put each layer inside a row of $q=\lfloor s/M\rfloor$ ticks for an even $M$ with $P/M$ between $5a/4$ and $3a/2$. The insertion on each row is fixed while the free gaps vary. The interpolation by transfer powers is holomorphic when their real parts stay positive and their total is fixed. Vary the physical spacing as a complex variable, changing the closing gap to compensate. There is a disk around $b$ of radius bounded below at fixed $I,a$ for large $P$. Trace Hölder with exponent $M$ on the marked rows and reciprocal exponents proportional to the real lengths on the gaps, as in [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md), bounds the normalized interpolation by
$$
   e^{\sum_z |h_z|}\,
   \frac{Z(Mq)^{k/M}Z((s-kq)/(1-k/M))^{1-k/M}}{Z(s)} .
$$
Here $Z$ varies only that clock. At fixed $P$ the ratio tends to one by convexity on a larger clock interval, since both clocks differ from $s$ by bounded numbers of ticks. The resulting Cauchy bound is uniform after mesh limits for large $P$. The discrepancy of the real spacings tends to zero in the ordered limits. This justifies the replacement even for cutoff-dependent readings and in the logarithm, since the fixed expectation is at least $e^{-\sum_z|h_z|}$.

**Replication.** On the actual $s$ cube enclose the marks in cells of side $B$. The spare $s-mB$ ticks can be left at an unmarked seam on each axis. Apply the same row Hölder bound with exponent $m$ on the occupied rows in each direction. As in [the subdivision argument](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer), the unmarked normalization costs $e^{o_D(1)}$ at fixed $P$. In fact the clocks on each axis with $k$ occupied rows are $mB$ and $(s-kB)/(1-k/m)$ against $s$, with already replicated axes of length $mB$. Each occupied row repeats alternately with its reflection. Thus the log expectation on the left of (1) is bounded by
$$
       \sum_{z\in I}\frac{1}{m^4}
        \log Z_n\!\left[\exp\!\left(h_z\!
            \sum_{j\in(\mathbb Z/m)^4}\chi(j)\tau_{Bj} F_z\right)\right]
                 +o_D(1),                                       \tag{3}
$$
after the spacing replacement. Here $\chi(j)=\prod_i\sigma_i^{j_i}$ for the four parity signs of the mark. We dropped the unmarked denominator on the replicated cube, at least one. One can translate the original copy to zero, with a possible common sign absorbed into $h_z$. Each term now uses just one reading and one coefficient, denoted by $F,h$ below. In the first case of §2 this is already an alternating source. In the second it is a uniform source.

## 3. The swap-odd case with the actual closing shift

Put $e_\pm=e_1\pm e_2$. The sublattice $\Gamma$ generated by $B e_+,B e_-,B e_3,B e_4$ has index two in the grid of step $B$. Its first two indices have the same parity. Hölder over the two translates and translation invariance bound the integral in (3) with $\chi=1$ by
$$
                 Z_n[\exp(2h\sum_{z\in\Gamma}\tau_z F)] .         \tag{4}
$$
Use coordinates $x=u e_++v e_-+x_3e_3+x_4e_4$. Both $u,v$ are integers or both half-integers. The two original periods in the plane are generated by $n e_-$ and $(n/2)(e_++e_-)$. Thus the $+$ clock has length $n/2$ with a shift of $n/2$ in $v$. The centers in (4) have $u,v\in B\mathbb Z$, compatible with these periods.

Use the exact positive diagonal transfer of [A4–5](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md). Put the $m/2$ rows of width $B$ at $u=kB$, with seams at $u=(k+1/2)B$. The seams are even height walls. The support radius in $u$ is at most $aD/2$ up to rounding, strictly below $B/2$ at large $P$. A diagonal reflection sends the row operator to its adjoint by the same change of variables in the Wilson integral, fixing the wall variables. The reflection in $u$ exchanges the first two axes and reverses both, so the mark changes sign and $v$ is unchanged.

For an even number $k$ of rows, trace Hölder with exponent $k$ on each row, including a possible unitary closing shift with norm one, bounds the integral by the geometric mean of the $k$ unshifted repeated-row integrals. For row operator $A$ the latter is $\operatorname{Tr}[(AA^*)^{k/2}]$. This repeats the row alternately with its reflection. The bulk factor is unchanged since the total number of original sites is unchanged.

Here all the rows before repetition are translates of one another, with the same transverse centers. Applying this bound to (4) gives the integral on the torus of **unshifted** periods
$$
           (n/2)e_+,\quad ne_-,\quad ne_3,\quad ne_4,             \tag{5}
$$
with source $2h(-1)^k$ at the centers $u=kB,\ v=lB,\ x_3,x_4\in B\mathbb Z$. The array is periodic since $m/2$ is even.

**Return to an ordinary rectangle.** In ordinary coordinates the planar periods in (5) also have generators $(n/2,n/2)$ and $(0,2n)$. Read $x_1$ with a shift of $n/2$ in $x_2$. A row centered at $x_1=jB$ has exactly the transverse positions and signs
$$
       x_2=(j+2r)B\bmod 2n,\qquad
       r\in\mathbb Z/m,\qquad (-1)^k=(-1)^{j+r}.                 \tag{6}
$$
Indeed $k=(x_1+x_2)/(2B)$. The $m/2$ rows of width $B$ are centered on the marks. Apply trace Hölder once more, now to this ordinary reading. Every repeated copy of a chosen row has the **same** transverse pattern as that row. Reflection in $x_1$ leaves $x_2$ fixed, and the mark is even under this reflection. The resulting integral on the ordinary rectangle of sides $(n/2,2n,n,n)$ has grid steps $(B,2B,B,B)$, and the sign alternates in $x_2$ only. Translation of the array and a common sign absorb the choice of $j$. This second use of Hölder removes the remaining shift without removing the alternation in (6).

## 4. From alternation to a bounded sixth difference

At this point the first case of §2 has an ordinary cube with an alternating axis of step $B$, and the second an ordinary rectangle with alternating step $2B$ along axis 2. In both cases write $d e_i$ for that step vector, $h_*$ for the current coefficient ($h$ or $2h$ up to sign), and $\chi_z$ for the signs of the current grid. On the full periodic array one has the **exact** identity
$$
 \sum_z\chi_z\tau_z F=\sum_z\chi_z\tau_z G,\qquad
 G=2^{-6}(1-\tau_{d e_i})^6 F,\qquad |G|\le1 .                   \tag{7}
$$
Indeed translation of the array by one such step changes its sign. The new mark is centered geometrically $3d$ past the original center. Its alternating binomial coefficients are symmetric about this midpoint, so at the new center it has the same four reflection parities as $F$.

Thin the array by Hölder over cosets of the grid of step $L=JB$ on all four axes. Each coset has constant sign by $4\mid J$. There are $J^4$ cosets in the first case, $J^4/2$ in the second. Thus the absolute source strength in each thinned integral is
$$
                              |t|=J^4 |h|.
$$
We can use the largest such integral. Translate the new centers to cell centers of spacing $L$. For the rectangle in the second case the marks are even in every ordinary coordinate. Shorten the last three periods to $n/2$ successively using rows of width $L$ centered at the marks. In each direction all row operators $H$ are identical and self-adjoint. The shortened count $T/2$ is even. Apply $\operatorname{Tr}H^{kr}\le(\operatorname{Tr}H^r)^k$ for even $r$ to obtain a factor of sixteen on the shortened log integral. This is exactly the volume ratio.

Consequently each summand on the right of (3), before the $o_D(1)$, is bounded by
$$
    O((1+P^3)/m^4)
       +\frac{1}{J^4 M}\max_{\pm}
         \log\mathbb E_{\mathrm{cube}}\exp(\pm t\sum_j G_j),       \tag{8}
$$
where $M$ is the number of cells of side $L$ on the final cube, $T^4$ or $(T/2)^4$, and $G_j$ are the translates at those cells. Use the unmarked bounds after mesh upper limits. Indeed in the second case $16/m^4=1/(J^4 M)$. In the first case there is no shortening.

## 5. A summable four-dimensional estimate

For a nonempty subset $S$ of the $M$ cells let $d_{ij}$ be periodic maximum distance in cells. Let $r_i$ be the largest dyadic integer no greater than $\min(R,\min_{j\in S\setminus\{i\}}d_{ij})$, with the empty minimum infinite. For sufficiently large $P$ at fixed $R$,
$$
       \limsup_D\left|\mathbb E_{\mathrm{cube}}\prod_{i\in S}G_i\right|
          \le\prod_{i\in S} C_0 r_i^{-\beta},
             \qquad \beta=6(31/32)^4>4 .                         \tag{9}
$$
The constant is independent of $R,P,S$. Here are details of the adaptation of [the local pressure proof, §§2–3](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm) from a spatial layer to four dimensions.

For a cell use the normalized chessboard seminorm, the expectation of alternating reflected copies in all cells to the reciprocal power of their number. For the prescribed placement at fractions $(.1,.2,.3,.4)$ of the cell width, permuting axes to put the translation in the prescribed direction, the holomorphic vector bound (4) there gives
$$
 \limsup_D\mathcal N_{m',L'}(G)
       \le C(d/L')^6\exp\big(C(1+P^3)/(m')^4\big) .              \tag{10}
$$
Here $L'$ is the cell width in ticks, $m'$ is the count along its axis and ratios use limiting values. Integrate the sixth derivative over six intervals of length $d/D$ and use Cauchy's estimate inside half the disk. The required small support, shift and reference conditions hold by choosing $J$ sufficiently large even at the shortest cell width $L/128$. For the prescribed placement one may place the original center at the required fractions, using the support slack for the other six translates. The same bounds hold for reflected orientations.

Translate the origin of a nested dyadic partition by whole cells, uniformly modulo $R$ on each axis. Start at side $RL$ and subdivide repeated parents until each occupied singleton reaches its side $r_i L$. The periodic cell counts are multiples of $2R$. Each child occurs once per parent copy up to reflections, so taking roots gives one child seminorm per child. The cells at which refinement stops are disjoint by nesting, as each contains just one mark.

If the center is at least $r_iL/64$ from all walls, the distinct center coordinates in the repeated singleton pattern have separations at least $r_iL/32$ on each axis. Place rows of width $L'=r_iL/128$ with the prescribed center offsets about these coordinates. These rows fit disjointly. Apply trace Hölder with exponent $m'$ equal to the cube side divided by $L'$ for each row. The total remaining length is $(m'-k)L'$ for $k$ occupied rows. Use reciprocal exponents proportional to the gap lengths, so every unmarked trace has clock $m'L'$ and the normalization cancels. Repeating on all four axes gives a geometric mean of the shorter-cell seminorms with the multiplicities of the original centers. Reflections preserve the remaining center coordinates and $L',m'$ have the required divisibility. By (10) such a center costs at most $C r_i^{-6}$, since for fixed $R$ the exponential there is eventually bounded by two at all the required scales. Use the unit bound otherwise.

For $r_i\ge64$, each coordinate offset is uniform on the $r_i$ half-integers in the cell in base-cell units. At least $31/32$ of those offsets meet the margin on either side. The fraction of good origins is therefore at least $(31/32)^4$. Take the geometric mean over the choices of origin, absorbing the bounded smaller scales into $C_0$. This proves (9).

For $|G_i|\le1$ use $e^{tG_i}\le\cosh t+G_i\sinh t$. Multiply the positive bounds, expand and apply (9). The coshes cost at most $Mt^2/2$ in the logarithm. The remaining sum is bounded by
$$
 \sum_S x^{|S|}
       \prod_{i\in S}\left(R^{-\beta}+
                   \sum_{j\in S\setminus\{i\}}d_{ij}^{-\beta}\right),
                   \qquad x=2^\beta C_0 |t| .
$$
The row sum of the distance kernel is at most
$K=\max(1,\sum_{j\ge1}(64j^3+16j)j^{-\beta})<\infty$ by the four-dimensional cube shell count. Each vertex chooses a constant or an arrow to another vertex. A singleton costs at most $MxR^{-\beta}$ after summing positions. For a connected component of size $k\ge2$ keep one spanning tree, discarding other factors at most one. Summing positions from the leaves costs at most $MK^{k-1}$. There are at most $k^k$ labeled arrow choices, and division by $k!$ removes the labeling. Use $k^k/k!\le e^k$ and exponentiate the sum over a single connected component, allowing overlaps. For $eKx\le1/2$ this gives
$$
 \frac1M\limsup_D\log\mathbb E_{\mathrm{cube}}e^{t\sum_i G_i}
         \le t^2/2 + x R^{-\beta}+2(eKx)^2.                      \tag{11}
$$
The expansion is finite at fixed $P,R$. Use (8) and let $P$ tend to infinity at fixed $R$. The unmarked cost per cell vanishes. Send $R$ to infinity last. The original test in (1) does not depend on $R$ by the spacing comparison. Since $J$ is fixed, this proves (1) for small coefficients. For a large coefficient one may use the trivial upper bound on its one-cell log cost in (3), or take its exponential out before applying the argument to the remaining cells. This completes the proof.

## 6. Spectral consequence and the residual scalar

In [the two-source bound (2)](WILSON_SOURCE_UPPER.md#2-two-source-integrals) for the all-even swap-odd reading take $h=l^{-2}$. Then $l^4p_l(h)$ is bounded by (1) and $\nu_F\{0\le E\le1/(bl)\}\lesssim l^{-4}$. Take $l=\lfloor1/(bv)\rfloor$ for small $v$ and use the total mass elsewhere. For the components with at least one negative ordinary sign use [the odd estimate](WILSON_ODD_UPPER.md#1-result). The finite decomposition of §2 gives (2) by Cauchy–Schwarz on the positive matrix of spectral measures, working on a common extraction for the finitely many readings.

For the all-even transposition-odd case, [the orientation sum argument](WILSON_ORIENTATION_SUM.md#3-application-to-the-wilson-source) strengthens (2) to a finite sum of inverse fourth moments and absolutely summable grid correlations. It uses (1) to control the normalized variance and then telescopes its increments on dyadic cubes.

In particular every bounded reading $A$ in the centered cube has
$$
             \nu_{A-\mathcal S A}\{0\le E\le v\}
                           \lesssim \|A\|_\infty^2 (av)^4 .
$$
The quadratic coefficient of [band rigidity](WILSON_BAND_RIGIDITY.md) is the coefficient of $\mathcal S A$ alone. The cross term on a shrinking positive band is bounded by the geometric mean of the two masses. The upper source comparison relies on a sign that becomes an alternating pattern, and supplies no corresponding estimate for the fully symmetric part. Even (2) permits spectral support reaching zero. The mass gap remains open.

The [replay](scripts/wilson_source_limit.py) checks both period identifications, the alternating row signs, each coefficient of the periodic sixth difference, the volume factors, finite shifted trace examples and the summability exponent. The Wilson operator estimates and limiting arguments are analytic proofs for review.
