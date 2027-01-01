# A power bound for separated Wilson threshold insertions

[Finite checks](scripts/wilson_threshold_insertion.py) · [Record](data/wilson_threshold_insertion.json) · [Orientation counts](WILSON_ORIENTATION_COUNTS.md) · [Reference trajectory](WILSON_SEQUENCE_SELECTION.md) · [Spectral pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference)

## 1. Result and inputs

Use the ordinary periodic $SU(2)$ Wilson reference cube of the [pinned construction](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM). Fix the period index $p$ before refinement. Write $D_i$ for the denominator at level $i$, $a_i=D_i^{-1}$, $s_i=\log D_i$, $n=P_pD_N$, $V=n^4$ and $H_i=B+\xi s_i$ with $\xi>0$. Use the actual central bare coupling $b=C.\mathrm{beta}(N,p)$ and the fundamental two-dimensional representation. There is one face per positively ordered axis pair at each site. The factor in the density at $f$ is $e^{-b(1-W_f)}$, where $W_f$ is the real half trace. These conventions are in `Lattice/Scale.lean`, `Gauge/MatrixGroup.lean`, `Wilson/Law.lean` and `RG/History.lean`.

The following is a deduction conditional on the pinned intermediate results for this family. Use the construction of `FullVolume/Finale/Program.lean` with the original `Run` and its witnesses retained. We use `Makes`, `Stock.Tabs`, `Scrim`, `Fridge` and the calendar inequality (4) below, as supplied by `FullVolume/Cross.lean`, `Forge.lean`, `Unlatch.lean` and `Hearth.lean`. We inspected the statements and did not rebuild the upstream formalization. On the more slowly varying calendars of [§6](#6-an-additional-choice-of-calendar-gives-saturation) the added argument gives vanishing excess for the full threshold count. This argument concerns the scheduled reference cubes. It does not assume a bound for a new pressure with a threshold source.

Let $B_f=\mathbf1_{\{b(1-W_f)\le t_f\}}$, with arbitrary deterministic thresholds, and let $r$ be the periodic maximum distance between face bases. Uniformly on this sequence,
$$
 \boxed{\displaystyle
  |\operatorname{Cov}(B_f,B_h)|\le
       \min\{1,n^{o(1)}(1+r)^{-25/4}\}.}                         \tag{1}
$$
An $n^{o(1)}$ upper factor means a bound by $C_{p,\epsilon}n^\epsilon$ for every $\epsilon>0$. In fact (1), up to absolute constants, holds for **any** two real bounded Borel gauge-invariant readings of modulus at most one, each on a fixed finite link stencil. The readings may change with $N$. In particular
$$
 \begin{aligned}
 \sup_f\sum_{h:r\ge R}|\operatorname{Cov}(B_f,B_h)|
      &\le n^{o(1)}(1+R)^{-9/4},\\
 \chi_B=V^{-1}\operatorname{Var}\sum_f B_f &\le n^{o(1)}.
 \end{aligned}                                                   \tag{2}
$$
The first bound follows from the $O((1+r)^3)$ sites on a shell. For the second, there are six faces per site. Absolute row and column sums also bound the $\ell^2$ operator norm of the separated covariance matrix.

## 2. Smooth one insertion without changing distant correlations

For an edge $e$ of $f$, write the other three edges of each of its six incident faces $g$ as a unit quaternion $v_g$ oriented so that $W_g=u\cdot v_g$ for edge value $u$. With probability Haar on $S^3$, let
$$
 A_{f,e}=\frac{\int_{b(1-u\cdot v_f)\le t_f}
                    \exp(bu\cdot\sum_{g\ni e} v_g)\,du}
                {\int \exp(bu\cdot\sum_{g\ni e} v_g)\,du},
 \qquad A_f=\tfrac14\sum_{e\subset f}A_{f,e}.
$$
The ratio is the exact conditional mean given all other links. Substitution $u=qv_f$ fixes the cap in the numerator. It follows that $A_{f,e}$ is real analytic on its surrounding links, including configurations with vanishing staple sum. It is gauge invariant and bounded by one. For disjoint enlarged stencils,
$$
     \mathbb E B_f=\mathbb E A_f,\qquad
     \mathbb E B_f B_h=\mathbb E A_f A_h .                         \tag{3}
$$
Condition first on all links except the chosen edge of $f$, then except the chosen edge of $h$. Each replacement is legal because the other factor avoids the integrated link. This proves the same identity for a product at any finite list of disjoint enlarged stencils.

For the more general assertion in §1 integrate **all** links of a reading's stencil, conditionally on the remaining links. In this ratio the bounded reading depends only on the integration variables. The interactions used are precisely the faces touching these links. The result is a local gauge-invariant analytic function of the surrounding links. Gauge invariance follows by changing the integration variables at the same time as the exterior gauge transformation. Again (3) holds at disjoint enlarged stencils. This argument does not approximate an indicator by uniform polynomial approximation.

Here is the derivative estimate needed for this use of the pinned inputs. Write $q_N,h_N$ for the order and power of the fine budget point. They satisfy
$$
          2^{q_N h_N}\le H_N.                                    \tag{4}
$$
Indeed the `Ahead` in `Run.bought` retains the `dusk` witness in `Unlatched`. Apply its first inequality to the actual adjacent stages using `step_paid` and `valid.pays`, just as at the end of `FullVolume/Hearth.lean`, `hearthstone`. See `MergeProof/Apres.lean`, `step_cost`. The subpower assertion about shifts **alone** in `Fridge` would be weaker. Also $b\asymp H_N\asymp_p\log n$ by the selected history and the fixed physical side.

For ordered left derivatives of length $j\le q_N$ use successive link increments with independent parameters $z_1,\dots,z_j$ in the order defining the derivative. The direction sizes on a fixed stencil are bounded by $M=C(1+C)^{h_N}$ since the budget threshold is at most one (`RG/Masks.lean`). Extend the matrix exponentials and inverse links holomorphically. Each face trace changes by at most $C' M\sum_i|z_i|$ when this last product is small, by expanding the finite product and bounding norms by exponentials. Thus at radii
$$
              |z_i|\le c/((1+b)jM)
$$
for $j\ge1$ the change in the log of the **integrand weight** is at most $1/4$, uniformly in the integration variables. This is also true after the fixed-cap substitution, since quaternion inverses there are matrix inverses. The denominator consequently differs from its real value by at most $(e^{1/4}-1)$ times that value. The complex numerator has modulus at most $e^{1/4}$ times that same real denominator. Cauchy's formula gives a derivative bound $C[C(1+b)jM]^j$. Its logarithm is $O((1+\log H_N)^2)=o(s_N)$ by (4). The bound holds over the whole group and is uniform in the tested reading. The zeroth derivative costs at most one.

## 3. Keep the scale dependence before passing to a limit

Let $A$ be any of these smoothed readings placed at the origin, and $F$ its literal translated family multiplied by $a_N^{-3}$. For a given sequence of readings the family can be filled out on the other periods by the same local rule or zero. By §2 this is `FullVolume.Tucked F 3` in `FullVolume/Hits.lean`. In fact `unpriced` multiplies by $a_N^3$, and `clothed` in `Push/RELAY_DIFFERENCE/RawTop.lean` requires regularity, the ordered derivative bounds and the global sup bound for the resulting $A$. Include the origin and all stencil vertices. The cost is `Sluggish` since it is $e^{o(s_N)}$. Use `newPersist` in `FullVolume/Forward.lean` exactly as in `FullVolume/Paid.lean`, `prepared_rows`, obtaining `Cream` with $E_N\le e^{o(s_N)}$. This step handles the flagged sectors, including the off-mask value. All estimates may be taken uniform in the readings by the displayed costs or by choosing a violating sequence.

Use `MergeProof/Biscuit.lean`, `pudding`, at $d=3$ **before** restricting the observation scale to a fixed index. Its quantifier on the column precedes the quantifiers on $m,k$ and the lattice motion. The column is a constant. Indeed `Push/FINITE_DETECTION/Low.lean`, `ref_low`, applies to every label below degree four for a simple group, and `Source/Construction.lean`, `constant`, identifies the unit cylinder exactly. Denote the constant by $a_N^{-3}c$. Write $\rho_m$ for the chessboard root seminorm in the tiling centered at zero of side $D_N/D_m$. This is the modulus of the normalized expectation of the product of reflected copies raised to the reciprocal number of cells.

For $\mathrm{ref}(3)\le k<N$ and $m\le k$ satisfying $D_k/D_m\ge \mathrm{coverSize}(k)^2$, the result, in the identity motion, reads
$$
 \begin{aligned}
 \rho_m(A-c)
 &\le 4 E_N\,\zeta(3,k)^{-1}\,
      \exp\!\left(5+(D_k/D_m)^4\,\mathrm{treasury}(k)\right)
          (D_k/D_N)^{3+1/8}.                                     \tag{5}
 \end{aligned}
$$
The bound is the same for a signed coordinate motion of the centered insertion, conjugating the constant when necessary. In detail, `cider` in `Biscuit.lean` uses `stakes` from `MergeProof/Strudel.lean`, $\|\mathrm{alto}(k,3)\|=a_k^{-3}$ and $\exp(\gamma s_k)$. The factor `flight` contributes $\exp(-\gamma s_N)$, where $\gamma=1/8$ by `Push/RELAY_DIFFERENCE/Estimate.lean`. Undoing the initial normalization contributes $a_N^3$. Finally `fly` in `MergeProof/Stove.lean` and `fog` in `MergeProof/Tender.lean` give $\zeta(3,k)^{-1}=H_k^{\mathrm{winter}(G,3)}$, a fixed power.

For a reading supported strictly inside the central chamber, the one-cell chessboard inequality gives $|\mathbb E A-c|\le\rho_m(A-c)$. The root seminorm of a constant is its modulus. By the triangle inequality we can replace $c$ in (5) by the actual mean for a factor two. The same reasoning applies to the motion copies. See `Cells/Embedded.lean`, `planted`, and `Cells/Chess.lean`.

## 4. Uniform choices of levels and placements

Write $L_i=D_{i+1}/D_i\ge3$. For each $m$ use the **first** $k\ge m$ with $D_k/D_m\ge \mathrm{coverSize}(k)^2$, as in `Stock.Tabs.chosen` with parameter one in `Overlay/Prior.lean`. This choice has two consequences.

* By `Tabs.pay` and `Vac/Treasury.lean`, `treasury_stage`, the positive part of $(D_k/D_m)^4\mathrm{treasury}(k)$ is $o(s_k)$ as $m\to\infty$. For $k<N$ this is uniformly $o(s_N)$ including bounded $m$ by splitting off finitely many indices.
* By `Tabs.cheap` and the positive constant lower bound on `fiat`, $L_i\le C(1+s_{i+1})^{1/4}$. For $m<N$, if $D_N/D_m\ge n^\eta$ with any fixed $\eta>0$, the opening condition already holds at $N-1$ for large $N$, since $\mathrm{coverSize}(i)=\lceil(\log H_i)^2\rceil$. Thus $k<N$. Minimality gives $D_k/D_m\le L_{k-1}\mathrm{coverSize}(k-1)^2$ when $k>m$, and the ratio is one otherwise. It is $n^{o(1)}$.

In particular for $m\ge\mathrm{ref}(3)$ and $d_m=D_N/D_m\ge n^\eta$ we have
$$
           \rho_m(A-\mathbb E A)\le n^{o(1)}d_m^{-25/8}.             \tag{6}
$$
The fixed stencils are then strictly interior. This argument uses the simultaneous finite bounds (5). No fixed-scale limit theorem is applied at moving indices.

For two bases at separation $r\ge n^\eta$, take the first $j\ge\mathrm{ref}(3)$ with $L=D_N/D_j\le r/2$. Then $L\ge r n^{-o(1)}$ by the block factor bound, allowing a constant depending on the fixed period when $j=\mathrm{ref}(3)$. Use $m=j+5$, so $d_m\mid L$ and $r n^{-o(1)}\le d_m\le L/243$. These indices exist for large $N$ and (6) applies with $\eta/2$.

Tile the torus in cells of side $L$ with site seams. Their count per axis is $P_pD_j$, even. Choose the shift so that both bases are at distance at least $3d_m$ from every face of their respective cells. A random shift fails a particular one of the eight coordinate conditions with probability at most $(6d_m+1)/L$, so such a shift exists. The two cells are distinct by the definition of $r$. Pull the insertions back to the fundamental cell with their own coordinate reversals and possible conjugations, retaining the transformed base as the anchor. By `Push/RELAY_DIFFERENCE/Placement.lean`, `offset`, the root on this larger tiling at any such margin is at most the centered bound (6) for the corresponding motion. Its hypotheses are literal translation, divisibility, interior support and the Wilson chessboard inequality. All hold here. In particular the reflected face can be specified using its original transformed corner, with the displaced positive-axis corner kept inside its stencil. Applying `planted` to these two occupied cells gives the product of the two bounds, $n^{o(1)}r^{-25/4}$. Equation (3) transfers it to the unsmoothed readings.

This proves (1) at each fixed positive power separation. For a requested loss $n^\epsilon$, take $\eta>0$ with $25\eta/4<\epsilon$. Below $n^\eta$ the trivial bound suffices, proving (1) in full.

## 5. What is excluded

Let $Y=\sum_f w_f(B_f-\mathbb E B_f)$ in a time slab of width $r_0$, with $\sum_f|w_f|^2\le1$. For an integer $R\ge2$ with $2R\le n-2r_0$, the two reflected supports at free gap $R$ are separated on both sides by at least $R$ ticks, allowing a one-tick adjustment for the bases. Equation (2) and the [positive transfer pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) give
$$
        \nu_Y(E\le\theta)\le e^{R\theta} n^{o(1)}R^{-9/4}.         \tag{7}
$$
This includes zero and negative signed energies. In particular if the free space is at least a fixed fraction of $n$, the band up to any fixed physical energy is $O(n^{-9/4+o(1)})$ by taking $R$ proportional to $n$. The estimate also holds in absolute value for the ordinary covariance of two normalized linear statistics on arbitrary sets separated by $R$, without the exponential factor. No estimate for conditioning on a full exterior is inferred from this two-point inequality.

For the common threshold, (2) confines any nonvanishing susceptibility excess of [Orientation counts §5](WILSON_ORIENTATION_COUNTS.md#5-a-necessary-variance-excess-for-an-unrestricted-count) to distances diverging more slowly than a fixed power of $n$. Indeed the fixed-offset covariances have the Gaussian limits there, the Gaussian tails are uniformly summable, and the actual tail beyond $n^\eta$ vanishes for every fixed $\eta>0$. The estimate on the intervening row is still subpower. In (5) the vacuum cost is charged for **all** sites at level $k$, and moving $k$ to a coarser level requires widening the original cell to keep the openings. The bound $e^{o(s_N)}$ does not imply a power of $\log n$. Thus this calculation alone proves neither $\Delta=0$ nor a mass gap.

## 6. An additional choice of calendar gives saturation

There is a stronger conclusion on a class of slowly changing calendars. Keep the source hypotheses in §1 and add the following size condition **on that same construction**. For large $i$, the stage index, block factors, order, power, support exponent, column cost, path bound and positive clip and width constants, including the reciprocals of the positive clip and width constants, at $i$ and the next step are at most $C(1+\log\log H_i)$. Keep a positive fixed kernel penalty. This is a choice before construction. We make no assertion that every previously selected calendar has this property.

Use also the real sampling and repair inputs specified in §9 below, in particular the $SU(2)$ filling estimate. They are analytic arguments in the companion work. The mixed insertion estimate below uses the exact identity **before** the final integration estimate in the pinned source. Neither this change to the argument nor the calendar choice and the resulting conclusion have been formalized here.

Under these assumptions, for thresholds in a fixed compact subinterval of $(0,\infty)$,
$$
  \boxed{\displaystyle
      \sup_f\sum_h |C_{fh}-C^G_{fh}| = O_p(b^{-1/100}),
        \qquad \Delta=0.}                                         \tag{8}
$$
Here $C^G$ is the finite three-color Gaussian projection covariance from [Count bands §2](WILSON_COUNT_BANDS.md#2-a-uniform-estimate-for-two-indicator-entries). The row estimate even allows a different deterministic threshold per face, using the same threshold for the Gaussian comparison at each face. For a common threshold the absolute difference of the two total variances divided by $V$ is at most six times this row bound. For any signs and any subset of faces, [§11](#11-the-whole-signed-count) gives decoupling in averaged total variation for the whole integer count, allowing the same varying thresholds. The ordinary geometry suffices. No additional diagonal transfer or rectangular partition ratio is required.

**Compatibility of the size condition.** In `FullVolume/Forge.lean`, proof of `dagger`, keep the invocation of `trident` with the same order sequence, kernel, support exponents $100+j$ and auxiliary count one. In `FullVolume/Trident.lean` the conclusion quantifies over the initial `Delays` **after** the sheet, rolls (including the factors), protection and stage data are fixed. In place of zero for the first entry of the initial delay $U$ in `dagger`, use
$$
               U.\mathrm{betaEntry}(j)=\exp(\exp M_j).
$$
Here $M_j\ge 2+j$ is a finite nondecreasing upper bound on the listed constants through stage $j+2$, with the actual chosen rolls. This changes no other field of $U$. The supplied delays dominate $U$, and `Paid.pays` in `Price/Intent.lean` bounds their entry at $J(i+1)$ by $H_i$. Use monotonicity and the at-most-one stage increments in `RG/History.lean`. The subsequent bar, wait, levels, `Unlatched`, `Run` and `Ties` steps go through with these choices, since the argument of `dagger` uses exactly the delay returned for that initial request. In particular the kernel, order of the choices and the central shooting rule remain as in §1. One retains the original normalized blocked laws at all levels of the resulting run. There is no retuning at an intermediate observation scale and no need to prescribe an upper bound on the fixed period $P_p$.

## 7. A sharper fine cost for a single bit

Put $Q=\log H_N$, $m(h)=\exp((\log\log h)^2)$, $B_i=\lceil(\log H_i)^2\rceil$ for the cover radius and $\tau_i=m(H_i)/\sqrt{H_i}$ for the flag threshold. The bit threshold is unrelated to $\tau_i$. We will use that the $E_N$ in (5) can be taken to satisfy
$$
                            E_N=H_N^{o(1)}.                          \tag{9}
$$
The global cost in §2 is sufficient for (1), but would be too large here.

It suffices to bound positive derivatives on the **healthy** set in `RG/Masks.lean`. Include every vertex of the incident faces in the fixed support. Then $|u-v_g|\le\tau_N$ for all six staples at the real point. After $u=qv_f$, set $v=\sum_g v_g\bar v_f$ in quaternion coordinates. We have $|v|\ge3$ for all sufficiently large $N$. Write $q_0=v/|v|$. The probability on the sphere with density proportional to $e^{bq\cdot v}$ has
$$
     \sup_{3\le |v|\le6}\mathbb E\left[(1+\sqrt b|q-q_0|)
                            e^{\sqrt b|q-q_0|}\right]\le C .
$$
Indeed the chord variable $s=|q-q_0|$ has Haar density proportional to $s^2\sqrt{1-s^2/4}$ on $[0,2]$. After removing $e^{b|v|}$ the remaining weight is $e^{-b|v|s^2/2}$. Integrate at $s\le b^{-1/2}$ for the denominator and rescale by $\sqrt b$ for the upper bound.

For $j\ge1$ put $M'=C\tau_N(1+C)^{h_N}$ with $h_N$ the budget power. On the polydisk of radii $c/(j\sqrt b M')$ in the ordered derivative parameters the holomorphic extension in §2 has $|v(z)-v|\le C'c/\sqrt b$. Cancel the same nonzero scalar $\exp(b q_0\cdot(v(z)-v))$ in numerator and denominator. The remaining exponential change has exponent of modulus at most $C'c\sqrt b|q-q_0|$. The displayed moment bound, with $|e^x-1|\le |x|e^{|x|}$, bounds the denominator change by half its real value for sufficiently small $c$. The numerator divided by the real denominator is bounded independently of the cap. The Cauchy cost is now
$$
          C(C j\sqrt b M')^j\le
                 \exp(O((1+\log Q)^3))=H_N^{o(1)}
$$
for all $j\le q_N$ by §6. The unmasked global value still costs one.

For clarity, track the remaining factors of `newPersist` in `FullVolume/Forward.lean`. The readout price and the off-mask section constant are fixed at degree three. In `Push/RELAY_DIFFERENCE/Opening.lean`, `seats` is **one**. The frame has only its unit, of grade $(0,0)$ by `Labels/Reference.lean`, `zero_degree`, and the low-label theorem in §3. Its core is zero. Thus `score`, `badCost` and `regCost` are all $H_N^{o(1)}$. In the formula for $E$ the factors are fixed constants, the fixed support cardinality, $1+\mathrm{columns}_N$, $\exp(81\,\mathrm{supportExponent}_N)$, and in one term $\zeta(3,N)/u_N$. Here $u_N=H_N^{-1/2}/4$ by `far` and `stub`, and $\zeta(3,N)=H_N^{-\mathrm{winter}(G,3)}$ with $\mathrm{winter}\ge4$. All these factors are bounded by $H_N^{o(1)}$. This proves (9).

Under §6 the proof of §4 also gives a useful explicit very-long-distance estimate. We have $L_i\le C Q$ for $i<N$, $D_k/D_m\le C Q^5$ at the first opening, and $\mathrm{treasury}(k)\le C Q^2$ by the formula for `fiat` for all large $k\le N$. The bounded initial levels have bounded cost. Hence for $r\ge \exp(Q^{30})$ the same level choices work, with $d_m\ge c_p r/(C Q)^6$ and $k<N$ since $d_m/L_{N-1}\ge B_{N-1}^2$. Keeping the factors in (5) gives
$$
       |C_{fh}|\le \exp(C_p Q^{22})r^{-25/4}\le r^{-6}.             \tag{10}
$$

## 8. Two marked copies at an intermediate stop

Work first with two identical bits translated by an aligned axial displacement. Choose $k<N$ with $H_k\sim H_N$ and $k\ge\mathrm{ref}(3)$. Put $\ell=D_N/D_k$. Take two distinct coarse sites $o_1,o_2$ with distance $d\ge B_k^2$, and place the smoothed marks at the corresponding embedded fine sites $\ell o_1,\ell o_2$. We use (3) when the enlarged stencils are disjoint. Use the common constant $c$ of §3, before changing it to the ordinary mean. For these estimates $|c|\le2$ eventually, by applying (5) at any fixed admissible $m,k'$ with $k'\ge\mathrm{ref}(3)$ and taking $N\to\infty$.

Let $R(U)=e^{J(U)}G(U)$ denote the unnormalized unmarked density at the stop, with $G$ the forced gas and $J$ the whole real exponent including its scalar. It is strictly positive at every field by the bare identity and the exact positive kernels. Use two commuting indeterminates $z_1,z_2$ with $z_i^2=0$. Push the fine density multiplied by
$$
          (1+z_1(A_1-c))(1+z_2(A_2-c))
$$
through the same kernels down to $k$, coefficient by coefficient. Call the result $X$. Then
$$
 \frac{[z_1z_2]X(U)}{R(U)}
       =\mathbb E[(A_1-c)(A_2-c)\mid U_k=U]                         \tag{11}
$$
almost everywhere for the normalized law at $k$, and its modulus is bounded by nine. This follows directly from disintegration and the common kernels. Normalization by the fine partition is the same as normalization by $\int R$ by `RG/History.lean`, `partition_eq`. We use (11) on exceptional fields as well.

Here is the precise representation used on the other fields. Put
$$
 \begin{aligned}
  \lambda&=\frac{\zeta(3,k)\ell^{25/8}}{4 E_N},&
  T&=4 E_N\ell^{-25/8}.
 \end{aligned}
$$
At the stop, in the two-variable algebra,
$$
 X=e^J\exp(z_1F_1+z_2F_2+z_1z_2 H)\,
     \mathcal G(K+z_1 g_1+z_2g_2+z_1z_2g_{12}).                     \tag{12}
$$
Here $K$ denotes the unmarked gas profiles, grouped by support and inventory. The sum $\mathcal G$ is over pairwise disjoint supports whose inventories exactly cover the flags, with the product of the indicated profiles. At zero markers $\mathcal G(K)=G$. A nonzero gas term of any of the four kinds on support $S$ has inventory $S\cap\mathrm{flags}\ne\varnothing$. Write $a$ for the support exponent at $k$, $c_B(S)$ for the connected cover number at $B=B_k$, and $S_\alpha$ for a profile's support. The bounds we need are
$$
 \begin{aligned}
 |F_i|&\le T,\\
 \lambda^2|H|&\le \exp(-a d/(2B+1)),\\
 \sum_\alpha e^{a c_B(S_\alpha)}\lambda |g_{i,\alpha}|&\le 1,
     &g_{i,\alpha}\ne0 &\implies o_i\in S_\alpha,\\
 \sum_\alpha e^{a c_B(S_\alpha)}\lambda^2 |g_{12,\alpha}|&\le 1,
     &g_{12,\alpha}\ne0 &\implies o_1,o_2\in S_\alpha .
 \end{aligned}                                                    \tag{13}
$$

We detail the extraction of this intermediate statement from the pinned inputs.

1. Use the proof of `MergeProof/Biscuit.lean`, `pudding`, through the call of `toast`. The single input there is $D_N^3(A-c)$. At the observation level $k$ the marker weight is
   $$
      w=\frac{\zeta(3,k)/4}{D_k^3 E_N/\mathrm{gainChart}(N,k)},
             \qquad \mathrm{gainChart}(N,k)=\ell^{1/8}
   $$
   by `Bid/Loan.lean`, `Push/RELAY_DIFFERENCE/Estimate.lean` and `MergeProof/Cashew.lean`. We may take a fixed coarse observation index in the opening condition since $k$ tends to infinity. The input column and initial $E_N$ are independent of $k$. The resulting `Yeast` in `MergeProof/Bakery.lean` includes format, remainder bound and the inequality
   $$
      w D_k^3 (v_k+\|x_k\|_1)\le\zeta(3,k)
   $$
   where $v_k$ is the remainder budget and $x_k$ the primary. This uses `rates` at $k$ and `marines`.
2. In `MergeProof/Caprese.lean`, proof of `baking`, use the full census `Stock.census` on two indices with identity motions, and the two placements obtained by iterated embedding from $o_i$. This satisfies `Migrating`, occupancy one and `Drake` by $d\ge B_k^2$ (`MergeProof/Paddle.lean`). The latter is a constraint in **stop** units. The other hypotheses are the same `Fiesta`, `Moonlit`, monotonicity and `Brine` used at the call of `filling` in `pudding`. Take the statement `hS` from `Accent.sentry` in `MergeProof/ChaletS.lean`, after the rewrites at $k$, before applying `vista`. This gives `Served` at exponent $a$ and cost one, for the actual push of the birth polynomial. The construction of the birth polynomial is also used in `MergeProof/Arbol.lean`, `vista`. Its coefficients are ordinary subset products. In particular the mixed coefficient has no extra factorial.
3. The definitions `Served`, `restore`, `Carton`, `Towed` in `MergeProof/Accent.lean` give exactly (12) upon replacing each formal variable by $D_N^{-3}z_i$. Thus the applicable weight for these coefficients is $\lambda=wD_N^3$. With just two indices the entries required to have degree at least two have only the mixed coefficient. By `Scoped` in `Push/GRID_APPROXIMATION/Nil.lean` their supports contain both centers. Each of the regular and forced mixed entries has the `Hit` bound of `Ac/Tree.lean` at either center, so the sum of moduli times $\lambda^2 e^{a c_B}$ is at most one. A support containing both centers requires $c_B\ge d/(2B+1)$ by the connected union definition in `Lattice/Support.lean`. This gives the $H,g_{12}$ bounds. `Flow` gives eligibility for the mixed gas terms.
4. The single entries are `liftF` and `liftK` in `MergeProof/Bakery.lean`. In `Source/Insertion.lean`, `exponentialEntry` has only the constant and masked regular sum because the degree-three frame has zero core. Thus the regular cost after rescaling is at most $\ell^{-3}(\|x_k\|_1+v_k)\le T$. The forced profile comes from `Format.carried`, `Format.forcing` and `remBound`. Its weighted absolute sum before multiplying by $\lambda$ is at most $\ell^{-3}\sqrt{\mathrm{forcedAllowance}_k}\,v_k$. Grouping by support and inventory can only decrease this sum. Since $\lambda\ell^{-3}v_k\le\zeta(3,k)\le1$, this proves the remaining bounds. In particular the polynomial inverse $\zeta(3,k)^{-1}$ **does not occur** in $T$.

## 9. The signed gas in the two-source identity

We use [the sampled-history argument (T1)–(T3)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md) and [the extension and gas estimates (T6)–(T10)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/repair.md). Only high levels $k$ with $h=H_k\sim H_N$ are used. Here $S=P_p D_k$, $W=S^4$, $\log W=O_p(h)$, $m=m(h)$, $\tau=m/\sqrt h$, and $R_*=h^{30}$. Write $\mathcal L_h$ for a fixed power of $1+\log h$ times a constant, allowed to change. The needed estimates follow on these levels at fixed $p$ by the following argument.

**Rarity.** Call a site dirty if an incident chord exceeds $m^{1/20}/\sqrt h$. For any list of $s$ distinct sites,
$$
         \Pr(\text{all dirty})\le \exp(-m^{1/13}s).                \tag{14}
$$
Here are the hypotheses and costs in this application of (T2). The stripped density integrates to at least $\exp(-W\mathcal L_h)$ by restricting every link to a $1/\sqrt h$ ball about identity. All flags then disappear, $G=1$, the squared rows are $O(\mathcal L_h/h)$ and the Haar price is $O(W\log h)$. On the whole space the gas is bounded in absolute value by $\exp(W e^{-m^{1/5}})$ by summing the per-site absolute budgets. Each dirty plaquette costs at least $m^{1/10}/\mathcal L_h$ in the clipped direct term, on either side of the clip. Signed permutations preserve the chord multiset. The squared rows are nonnegative. Masked cubic, quartic and loop terms cost at most $C W\mathcal L_h(h(\tau^3+\tau^4)+2m\tau^2)=o(W)$ by the leg bounds and the regular additive cost is at most $Wh^{-11/10}$. These bounds use `RG/PathActions.lean` and `RG/Activities.lean`, as in [the input calculation §1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#1-density-at-the-final-coarse-scale).

For the probability of a dirty site conditioned on the fine field, the fine radius needed is at most $C\ell(J(k+1)+10)$, including the sample tags. This is the cone sum from [the input calculation §2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/history.md#2-how-the-four-observations-can-be-sampled) starting at level $k$, using $L_i\ge3$ and the unit stage increments. Disjoint cones use conditionally independent samples. The fine functions are gauge invariant and transform under reflections and translations about embedded coarse sites by the kernel symmetries. Choose the first prefix $a_*=D_j$ above $C'(J(k+1)+10)$, with $C'$ large enough that each cone fits strictly inside a centered cell. For all large $k$ we have $j\le k$ and $a_*\le\mathcal L_h$ by §6. Thus $a_*\mid S$ and $S/a_*$ is even. This avoids any extra period assumption at the high levels.

Select a residue class modulo $2a_*$ containing at least $s/(2a_*)^4$ tested sites. Tile with side $a_*\ell$ in fine units and site seams on the embedded grid, centering the selected sites up to a rounding of one coarse unit. Their cells have identical orientation. The fine Wilson chessboard inequality for this sublist bounds its probability by $\Pr(\mathrm{repeated})^{s/((2a_*)^4 M)}$ with $M=(S/a_*)^4$. The repeated event has one test in every cell. Reflected centers still belong to the embedded grid, so the repeated integral uses the actual coarse field law through the disjoint cones. At least $M/4$ different plaquettes violate the chord bound. Thus the log probability is at most $-M m^{1/10}/\mathcal L_h+W\mathcal L_h$. Since $W/M=a_*^4$ and $m^\epsilon$ beats every $\mathcal L_h$ for fixed $\epsilon>0$, this proves (14). No reflection positivity of an effective blocked action is used.

Join dirty sites at distance at most $R_*$. With probability at least
$$
               1-\exp(-m^{1/20}),                                  \tag{15}
$$
both centers are farther than $R_*$ from every dirty site and every dirty component has at most $h^3$ sites. The center exclusions cost at most $C R_*^4 e^{-m^{1/13}}$. A larger component contains a connected subset of $s=\lfloor h^3\rfloor$ sites. There are at most $W(C R_*^4)^{2s}$ such subsets by tree traversal, and (14) applies to each. This proves (15). These exponents leave room for all fixed powers of $\log h$ inside the comparison of the logarithmic costs.

**Comparison on this event.** Use the [finite $SU(2)$ filling estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/repair.md#1-a-finite-su2-filling-estimate) and the erasure in its §2. We spell out how the signed denominator and marked coefficients are handled. Off the dirty sites (T6) holds. For a component $C$, let $g_C$ be the sum over short unmarked labels covering exactly its flags, with compatibility, where short means support diameter less than $R_*/20$. For no flags put $g_C=1$. A short active label is within $R_*/10$ of the component it covers, including its final flag reads, since it has a nonempty inventory. The different components' short labels therefore do not interfere.

Erase the other components first. In the filling construction the mesh lengths are between $r_*$ and $2r_*$ with $r_*=\lceil A/\sqrt\tau\rceil$ and $A$ fixed sufficiently large. Outside the dirty set the chord bound is below $r_*^{-2}$ eventually. Filling the boxes meeting the selected dirt keeps the clean prescribed subfaces and gives chords $\le C_*/r_*^2<\tau$ in those boxes. All changes are within $O(r_*)$ of that dirt. This leaves the short sum for $C$ unchanged. Erasing the remaining component changes at most $h^2|C|$ links for large $h$, since $r_*^4=O(h/m^2)$. For $l$ changed links the full log density changes by at most $C h l$, by the positive noise factors in the last kernel, with coefficient $O(h)$. The nongas exponent changes by at most $h\mathcal L_h l$ as in (T8). Indeed the kept tests have radius at most $\mathrm{relaxation}\cdot\log(2/\tau)+2$, the path weights pay the polynomial counts of placements reading a link, and the support exponential controls the regular terms at distance $d'$ by $C h^{-11/10} e^{-d'/\mathcal L_h}$ per anchor. Consequently the gas with $C$ alone is at least $e^{-h^4|C|}\ge e^{-h^7}$, by comparison with the now empty gas. This uses positivity for complete configurations, which follows pointwise from `History.Transfer`.

A long label needs $c_B(S_\alpha)\ge R_*/(20(2B+1))$. When $C$ alone remains, all other active labels hit one of its at most $h^3$ dirty sites, so their unrestricted absolute product sum is at most $\exp(h^3 e^{-m^{1/5}})$. Spending half the long support weight bounds the discarded sum by $h^3 e^{-R_*/\mathcal L_h}\exp(h^3 e^{-m^{1/5}})$, negligible relative to $e^{-h^7}$. We obtain
$$
                        g_C\ge\tfrac12 e^{-h^7}.                    \tag{16}
$$

In the full configuration every active **marked** gas label in (12) is long, since it contains a center and a flag. For a fixed list of long labels of either kind, call a component touched when a flag lies within $R_*/8$ of one of their supports. The short labels for every untouched component sum exactly to its $g_C$, with no remaining compatibility condition against this list. For a touched component, the absolute short sum with any remaining restrictions is at most $\exp(h^3e^{-m^{1/5}})$. After division by $g_C$ this costs at most $e^{2h^7}$ per touched component. A long label of cover number $q$ touches at most $C'(1+q B/R_*)$ components. To see this, traverse a tree joining the $q$ covering centers with steps of length at most $2B+1$. The support points near distinct components are separated by at least $3R_*/4$, so visits to their respective covering centers are at least $R_*/2$ apart for large $h$. This proves the count even for a wrapping support.

Since $q\ge R_*/(20(2B+1))$, half the support exponential pays all these costs. A further quarter supplies $e^{-R_*/\mathcal L_h}$ per long label. In absolute coefficient sum with weights $1,\lambda,\lambda,\lambda^2$, (13) supplies at most three for the marked labels before this discount, while the unmarked budget is at most $We^{-m^{1/5}}$. Dropping remaining compatibility and summing over all nonempty long lists therefore gives
$$
    \left\|\frac{\mathcal G(K+z_1g_1+z_2g_2+z_1z_2g_{12})}
                    {\prod_C g_C}-1\right\|_{\lambda}
     \le \exp\!\left[(We^{-m^{1/5}}+3)e^{-R_*/\mathcal L_h}\right]-1
     \le e^{-h^3}.                                                \tag{17}
$$
The weighted coefficient sum is submultiplicative since products with a repeated marker vanish. The zero-marker coefficient in (17) compares the actual $G$ with $\prod_C g_C$. Thus each positive-degree coefficient of the marked gas **divided by $G$** costs at most $2e^{-h^3}$ in this weighted norm. There is no separate unnormalized volume factor in this ratio.

Combining (12), (13) and (17), the modulus in (11) on good fields is at most
$$
      T^2+\lambda^{-2}e^{-a d/(2B+1)}
                 +2 e^{-h^3}(2T/\lambda+\lambda^{-2})\le C T^2.
$$
Here $\lambda T=\zeta(3,k)$ has fixed polynomial inverse, $a\ge100$, $d\ge B^2$ and $B\asymp Q^2$. On the complementary event use nine from (11), **before** estimating any signed components separately. Since $\mathbb E A-c=O_p(D_N^{-25/8+o(1)})$ by (5) at fixed indices, the aligned covariance satisfies
$$
        |C_{12}|\le C E_N^2\ell^{-25/4}
             +9e^{-m^{1/20}}+O_p(n^{-6}).                           \tag{18}
$$
The same expectation of the product applies to the original bits by (3).

## 10. From aligned pairs to the complete row

For
$$
                   b^{1/200}\le r\le \exp(Q^{30})
$$
take $k$ the first index with $\ell=D_N/D_k\le r/(4B_N^2)$. Then $k<N$, $H_k=H_N-\xi\log\ell\sim H_N$, and $\ell\ge r/(C Q^5)$ by §6. Put $d=\lfloor r/(2\ell)\rfloor$. This gives $d\ge B_k^2$, and $s=d\ell\le r/2$. Since $r=n^{o(1)}$ the sites $0,d e$ are that distance apart in stop units along any chosen coordinate axis $e$. Thus (18) applies to the autocorrelation of each individual threshold mark translated by $s e$.

To see why this suffices, choose an axis attaining the maximum displacement and order the two marks such that the displacement in this coordinate is $r$. A centered bit of either face orientation is a Hermitian cut or one-step insertion in this clock. In a cut the links are fixed. In a one-step row reversal conjugates or inverts the holonomy without changing the threshold event. Write $u,v\in\{0,1\}$ for their widths and $A,B'$ for the corresponding centered marks. Let $c_A(j),c_{B'}(j)$ denote their axial autocovariances at displacement $j$ with no transverse translation. They are nonnegative and nonincreasing from their respective widths up to $n/2$. Indeed the spectral terms for $A$ have the form $|J_{ab}|^2\lambda_a^{j-u}\lambda_b^{n-j-u}/Z$, with positive transfer eigenvalues. Pairing $a,b$ with $b,a$ gives a nonnegative multiple of a hyperbolic cosine in $n/2-j$. The same holds for $B'$.

For the mixed product the free gaps are $r-u$ and $n-r-v$. Use the square roots of the two autocorrelation weights below in Cauchy–Schwarz, dropping the transverse character of modulus one. The result is
$$
           |C_{fh}|\le \sqrt{c_A(r)c_{B'}(r+v-u)}
                       \le \sqrt{c_A(s)c_{B'}(s)}.
$$
Indeed the average of the two forward exponents $r-u$ and $(r+v-u)-v$ is $r-u$, and the average of the return exponents $n-r-u$ and $n-(r+v-u)-v$ is $n-r-v$. Both autocorrelations are evaluated far from contact. This argument only uses ordinary Wilson transfer positivity.

Consequently in the intermediate range,
$$
          |C_{fh}|\le b^{o(1)}r^{-25/4}
               +9e^{-m(H_k)^{1/20}}+O_p(n^{-6}).
$$
The last two errors summed through this range decay faster than any fixed inverse power of $b$. Indeed $m(H_k)^{1/20}=\exp((\log Q+o(1))^2/20)$ eventually exceeds $Q^A$ for every fixed $A$, while the number of sites is at most $C e^{4Q^{30}}$. The power term summed on four-dimensional shells costs $b^{-9/800+o(1)}$. The remaining very long distances cost $O(e^{-2Q^{30}})$ by (10).

On distances below $b^{1/200}$ use the uniform entry bound $O(b^{-1/29})$ from [Count bands (3)](WILSON_COUNT_BANDS.md#2-a-uniform-estimate-for-two-indicator-entries), for a row cost $O(b^{1/50-1/29})$. Its shell and two-ball density proof works for two different thresholds in the stated compact interval. In particular it needs only the direct Wilson mean bound. The Gaussian row outside this small ball is $O(b^{-4/200})$ by the squared projection tail [there, (5)](WILSON_COUNT_BANDS.md#3-small-nonzero-momenta), using the same entry bound $C|P_{fh}|^2$ for mixed orientations and the third multiplier difference for the whole finite matrix. All these errors are $O_p(b^{-1/100})$, proving (8).

For general fixed stencils [a sequence of one-link updates](WILSON_STENCIL_SUMS.md#2-smooth-a-fixed-stencil-at-the-healthy-cost) gives (9). The cost of a growing stencil need not satisfy (9). In particular treating two sites at distance $d$ as one new insertion in §3 would pay at least $d/(2B_N+1)$ in connected cover number, inside an exponential. The two separate markers in §8 avoid that cost for the variance calculation. The conclusion leaves the general spectral gap question open.

## 11. The whole signed count

Under §6 let $I$ be any deterministic set of $m$ distinct faces, $\epsilon_f\in\{-1,1\}$, and
$$
        S=\sum_{f\in I}\epsilon_f B_f .
$$
Let $\mathcal E$ record any links at minimum vertex distance tending to infinity in lattice ticks from the used faces. Then
$$
   \boxed{\displaystyle
       \mathbb E\|\mathcal L(S\mid\mathcal E)-\mathcal L(S)\|_{\rm TV}
             \longrightarrow 0.}                                    \tag{19}
$$
Here variation uses tests of modulus at most one. When $m\to\infty$, either law in (19) may be replaced by the law of a normal variable of mean $\mathbb E S$ and variance $\operatorname{Var} S$, rounded to the nearest integer. The variance is then comparable to $m$. We give details to separate this consequence from the extra geometry used in [Orientation counts §5](WILSON_ORIENTATION_COUNTS.md#5-a-necessary-variance-excess-for-an-unrestricted-count). See also [Stencil sums](WILSON_STENCIL_SUMS.md) for a broader class of readings.

**Conditional normal approximation.** Take $m\to\infty$ and $Y=(S-\mathbb E S)/\sqrt m$. Its variance is bounded by (8), the estimate $|C^G_{fh}|\le C|P_{fh}|^2$ for the curl projection $P$, and $\sum_h|P_{fh}|^2=P_{ff}\le1$. Use the [fixed-box coupling (3)–(4)](WILSON_ORIENTATION_COUNTS.md#2-comparing-threshold-covariances-with-gaussian-ones) on the ordinary torus with weights $w_f=\epsilon_f/\sqrt m$ on $I$, zero elsewhere. The fixed-window input there follows from [Sparse links §6](WILSON_SPARSE_LINKS.md#6-fixed-windows-without-any-pressure-assumption) using $n\ge b$. The projection comparison allows distinct radii in its two slots. The mixed-entry errors in each fixed box are uniform for the present thresholds by compactness. Indeed any violating sequence has a subsequence with all its finitely many thresholds converging, and all limiting spheres have Gaussian probability zero.

For clarity, at fixed box length $L$ denote the Dirichlet projection by $Q_L\le P$. Given a three-color standard normal $\xi$ on face space, put $z=Q_L\xi$. Use $R$ equal to the sum with coefficients $w$ of the centered Gaussian indicators regressed on $z$. Each regression uses only $z_f$, adding a three-dimensional normal with covariance $(P-Q_L)_{ff} I_3$ before applying the ball test. Write $C^{Q_L}$ for the regressed covariance. In the coupling, $z$ is sampled with its fixed product law on the box ranges independently of the frozen exterior. For fixed $L$ all links of $\mathcal E$ are frozen for large $n$ by retaining only the boxes needed for $I$. Then
$$
 \begin{aligned}
  \mathbb E R^2&=w^\mathsf T C^{Q_L}w,\\
  \mathbb E YR&=w^\mathsf T C^{Q_L}w+o_{n\to\infty;L}(1).
 \end{aligned}
$$
Choose a packing translation with $w^\mathsf T(C^G-C^{Q_L})w$ at most its translation average, which vanishes in the successive limits by (3) there. Combining these identities and (8) gives
$$
      \lim_{L\to\infty}\limsup_n\mathbb E|Y-R|^2=0 .
$$
Thus $\operatorname{Var}R$ differs from $\sigma^2=\operatorname{Var}Y$ by a quantity tending to zero in the same limits.

At each fixed $L$, $R$ is a sum of independent centered box variables of size at most $C_L/\sqrt m$ with bounded total variance. Its law approaches $N(0,\operatorname{Var}R)$ in $W_1$. Indeed pass to a subsequence of convergent variances, use the Lindeberg theorem for positive limit and Cauchy–Schwarz for zero limit. The bounded second moments give uniform integrability of absolute values. Coupling the two centered normals by the same standard normal and using independence of $R$ from $\mathcal E$ now gives
$$
        \mathbb E W_1(\mathcal L(S\mid\mathcal E),
                    N(\mathbb E S,\operatorname{Var}S))=o(\sqrt m).   \tag{20}
$$

**Integer smoothing.** Greedily choose $c m$ compatible targets, for example by keeping their bases more than ten ticks apart. By [the one-edge mixtures](WILSON_GROWING_TESTS.md#2-randomizing-one-bit-while-fixing-its-neighbors) and independent thinning, except with probability $o(1)$ at least $c' m$ of the target bits are independent fair bits after fixing the remaining outcomes, including $\mathcal E$. All other used bits stay fixed. This uses a single threshold assignment, extended arbitrarily to unused faces within the allowed interval. Hence total variance gives $\operatorname{Var} S\ge c''m$ eventually. Conditional on those choices the count on the good event is a translate of a binomial variable, complementing the negative bits. By unimodality and the central mass bound the expected conditional variation cost of translation by $j\in\mathbb Z$ is at most $C |j|/\sqrt m+o(1)$, with error independent of $j$. On the exceptional event charge two. Conditional convexity gives the claim for $\mathcal L(S\mid\mathcal E)$.

Rounding the normal in (20) adds at most $1/2$ to $W_1$. Its rounded law has the same translation bound, by integrating the absolute derivative of the normal density before rounding. Convolve both integer laws with the uniform distribution on $0,\ldots,h-1$, $h=\lfloor\delta\sqrt m\rfloor$ for fixed $\delta>0$. Their expected distance after convolution is at most $2(o(\sqrt m)+1/2)/h$ by (20) and the distance between translated uniforms. Undoing the two convolutions costs at most $C\delta+o(1)$. Send $n\to\infty$ then $\delta\downarrow0$. Averaging gives the same comparison for the marginal. This proves (19) for diverging $m$. For bounded $m$ apply [the sparse-link estimate](WILSON_SPARSE_LINKS.md#1-estimate) to the at most $4m$ links involved. Subsequence selection covers arbitrary $m$.

For a count supported in a slab of width $r_0$ with $n-2r_0\to\infty$, let $F$ be any uniformly bounded function of the count, centered in the ring law. For every $\theta_n\downarrow0$ one obtains
$$
                          \nu_F(E\le\theta_n)\to0 .
$$
Use a diverging free gap $g\le(n-2r_0)/2$ with $g\theta_n\le1$. The reflected copy is an exterior test in (19), and the [positive pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) dominates $e^{-1}\nu_F(E\le\theta_n)$. This is an absolute estimate including zero and negative signed transitions. Functions of the entire bit array are outside this conclusion.

## 12. Why this power alone leaves a continuum gap open

Here is a one-clock spectral example separating the conclusions. It uses no gauge action. Let the physical period $L\ge1$ and ticks per unit length $D\ge2$ be integers, with $n=DL$. Write $\alpha=25/4$. Take a diagonal positive transfer with ground eigenvalue one, slow eigenvalues $e^{-E_k/D}$ for $E_k=k/L$, $1\le k\le L$, and one fast eigenvalue $e^{-1}$. Its period trace is
$$
            Z=1+\sum_{k=1}^L e^{-k}+e^{-n}.
$$
The ground state is unique and the trace is bounded uniformly. Use a self-adjoint observation with only ground-to-excited entries and their transposes, with squared matrix elements $1/2$ for the fast state and
$$
            a_k^2=\frac{D^{-\alpha}}{2L}\, E_k^{\alpha-1}
$$
for the other states. Its mean is zero. Its operator norm is at most one since the sum of these squared entries in the ground row is at most one. It has ordinary variance bounded below.

For a gap of $j$ ticks the pairing is
$$
 Z^{-1}\left[\tfrac12(e^{-j}+e^{-(n-j)})
      +\sum_k a_k^2(e^{-j E_k/D}+e^{-(n-j) E_k/D})\right] .
$$
It is $O((1+\min(j,n-j))^{-\alpha})$ uniformly in $D,L$. Indeed for $0\le t\le L$ the sum $L^{-1}\sum_k E_k^{\alpha-1}e^{-t E_k}$ is $O((1+t)^{-\alpha})$. For $t\ge1$ integrate $x^{\alpha-1}e^{-tx}$ on each interval $[k/L,(k+1)/L]$, using $e^{-t/L}\ge e^{-1}$, then enlarge the integral to the positive axis. For smaller $t$ use the trivial bound. Thus the unscaled test has the indicated power decay, and the low physical energy weight vanishes under refinement at fixed $L$.

Now multiply the observation by $D^{25/8}$. At every fixed $0<t<L$ take $j/D\to t$ as $D\to\infty$. The fast term disappears. Then take $L\to\infty$. The return term vanishes by the same integral bound and the forward term tends to
$$
 \frac{1-e^{-1}}{2}\int_0^1 E^{21/4} e^{-tE}\,dE.
$$
Its spectral measure charges every $(0,\mu)$ with $\mu>0$. Thus a power upper bound of the form (1) and a bounded one-clock trace allow a gapless rescaled signal. This example does not claim a simultaneous rectangular transfer family. [The Maxwell example](WILSON_MAXWELL_OBSTRUCTION.md) addresses the separate pressure obstruction with four-axis symmetry.

### Finite checks

Run `python3 scripts/wilson_threshold_insertion.py` to reproduce the [record](data/wilson_threshold_insertion.json). The script checks a quaternion subgroup analogue of the heat bath and the normalized two-marker push, a signed three-component gas with exact flag coverage, the mixed-width transfer inequality, and the exponent arithmetic, all using integers or rational numbers. The [Lean checks](UnifiedTheory/Audit/WilsonCountBands.lean) bound a normalized marker, the mixed coefficient in §9 and a weighted exceptional contribution, and check the row exponents. These tests cover finite identities and inequalities. They do not certify the analytic inputs or formally verify the limiting argument.
