# A finite-volume chart estimate with relative entropy per site

29 December 2026 · Proposed proof for review · [Overview](WILSON_FINITE_CHART_PRESSURE.md) · [Earlier infinite-state proof](WILSON_STRETCHED_WILSON_CHARTS.md)

## 1. Result

Take four-dimensional isotropic $SU(2)$ Wilson theory with coefficient $b$ multiplying half the trace, $B=\sqrt b$, and put
$$
       \delta=1/100000,\quad t_B=B^\delta,\quad N=\lceil t_B^4\rceil,
             \quad S=e^{t_B},\quad \xi=1/128.
$$
Allow the finite quotients in [the mirror comparison](WILSON_MIRROR_ENTROPY_COMPARISON.md#1-geometry-and-variational-inequality) with shortest period $M\ge S^5$, including ordinary tori of arbitrary aspect and parity in this range. For a competing law $\nu$ write
$$
        k_\Lambda(\nu)=V^{-1}D(\nu\Vert\mu_\Lambda)+1/M ,
$$
where $V$ counts sites. At each vertex $z$ take the translate of a specified open cube of side $2\le D\le S^{3/2}$. Mark its failure $B_D(z)$ if there is no rooted Coulomb section with scaled logs $a$ and canonical primitive satisfying
$$
                 \|a\|_\infty+\|T_{\rm op}^*a\|_\infty
                                            \le B^{\xi/2}.
$$
The section has $D_{\rm grad}^*a=0$ on the open cube, and the link exponential uses $a/B$ as in [the chart formula](WILSON_TRANSVERSE_WILSON_SCORE.md#1-coordinates). We propose, for sufficiently large $B$,
$$
  \boxed{\displaystyle
       V^{-1}\sum_z\nu(B_D(z))
              \le e^{-t_B^3/4} + D^4 S^{50000} k_\Lambda(\nu).}      \tag{1}
$$
For the ordinary Wilson law the average on the left equals the probability for **any fixed translate**. For a general change of law the averaging is essential to this proof. In particular for $M\ge e^{t_B^3}$ the ordinary failure probability is at most $e^{-t_B^3/5}$. The large power of $S$ in (1) is a coarse allowance only.

## 2. Induction

Use $L_j=256 B^{j\xi}$ through the first $J$ with $L_J\ge S^{3/2}$. Prove simultaneously for every allowed quotient, law, and side $2\le D\le L_j$ that the averaged failure probability is at most
$$
           D^4 A_j(e_0+k_\Lambda(\nu)),\qquad
                e_0=e^{-t_B^3/3},\qquad A_j=B^{100(j+1)} .           \tag{2}
$$
Sides and collar widths can be rounded to integers. All fixed factors in what follows are independent of $j$ in this range. Since $J+1\le 3t_B/(\xi\log B)$ for sufficiently large $B$, $A_J\le S^{38400}$. This proves (1) from (2) after absorbing $D^4 A_J$ into the first exponential.

At $j=0$ the small-chart construction for bounded cubes needs just the individual face chord bounds $c B^{-1+\xi/2}$ with sufficiently small fixed $c$. Indeed gauge along coordinate paths, then use the inverse function theorem for the rooted open divergence equation, as in [the bounded-size proof](WILSON_EXTENDING_THE_CHARTS.md#1-statement-and-initial-size). A violation implies $b J_z\ge c' B^\xi$ for an incident cell, since the price is half the squared chord. Apply [the cell estimate (3)](WILSON_MIRROR_ENTROPY_COMPARISON.md#3-a-starting-small-cube-bound) to each offset and use $\xi>3\delta$. This gives (2) at zero.

In the step write $k=k_\Lambda(\nu)$ and $U_j=A_j(e_0+k)$. For every **individual** length $1\le r\le C L_{j+1}$ use a working cube about the desired center with
$$
               H=r B^{4\xi},\qquad L\asymp C_1 (N+1)^2 H .           \tag{3}
$$
Choose $C_1$ sufficiently large for all fixed stencils and reflected displacements. Thus $L/r\le B$ and $L\le S^3$ for large $B$. Use [the coarse joining lemma](WILSON_COARSE_FRAMES.md#1-cover-and-inputs) with
$$
             s_0=\max(8,\lfloor\min(L_j,r)/16\rfloor) .
$$
The input sides $12s_0+1$ are at most $L_j$. The count of coarse centers per axis is at most $C B^{5\xi+8\delta}$. Off the union of the input failures, the working section exists with scaled norms summing to at most $B^{11\xi}$, by [the joining bound (6)](WILSON_COARSE_FRAMES.md#4-consequence) using $\log(2L)\le C t_B$. Indeed $10\xi+18\delta+\xi/2<11\xi$ and the smallness condition of that lemma holds. Take a smooth cutoff of the type in [the transported cutoff estimate](WILSON_TRANSPORTED_CUTOFF_ESTIMATE.md#1-estimate), one here and supported where both scaled norms are at most $B^{23\xi/2}$. This exponent is below $1/10$. The probability of $\chi<1$ **averaged over translated centers** is at most
$$
                  C L^4 U_j\le B^5 r^4 U_j .                        \tag{4}
$$
Indeed for each input offset take (2) at its own side, and use the coarse count $O((L/s_0)^4)$. No independence of the input charts is needed. Only the indicator of the existence of the section with these bounds is used outside the support.

## 3. Oscillations at a matched length

Use the six-vector $X(z)$ of [the Gram construction (3)](WILSON_COLOR_GRAM_REFLECTION.md#3-a-wilson-reading-with-the-required-symmetry) at scale $r$, using a rooted cube of radius $C_2 r$ and a symmetry-preserving cutoff there. The cutoff is one at scaled norms up to $B^{12\xi}$ and zero beyond $B^{1/10}$. At each tested center $z$, allow an arbitrary predetermined displacement to another center $z'$ of size at most $C_3 r$, including the reflected centers in the output families of the [signed comparison](WILSON_PENALIZED_GRAM_TEST.md). Choose the constants in the order filter support, $C_2$, $C_3$, and lastly $C_1$. Use a working cube (3) about $z$ for each comparison, with the **same side and placement relative to $z$** regardless of the paired displacement.

On $\chi=1$, the restriction of that working gauge to each local cube supplies both local sections within the one region of their cutoffs, by [the restriction estimate](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart) and $23\xi/2+2\delta<12\xi$. By [the change of frame for a smoothed curl](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) each reading can be compared to its version in the working gauge, up to an orthogonal color transformation and error at most $C B^{-1+24\xi}$. Use the central vertex for the transition on the four incident face bases in each orientation. The transition changes by at most $C B^{-1+12\xi}/r$ over those vertices and the normalized curls are bounded by $C B^{12\xi}$, so the stated error suffices.

Put $l=t_B^2$ and $E=B^{\xi/4}$. For a fixed sufficiently small $\epsilon>0$ apply [the cutoff tail (2)](WILSON_TRANSPORTED_CUTOFF_ESTIMATE.md#1-estimate) at a fixed small multiple of $\epsilon l$ to each required difference of normalized curls in the working gauge. Its hypotheses hold since $B^{23\xi/2}(r/H)^3=B^{-\xi/2}$. This is a bound for the internal Wilson law at any given pins, of the form
$$
              C e^{-t_B^3/2} + C B^3\Pr(\chi<1)
$$
for the event of a large difference and $\chi=1$. Here $e^{-c_\epsilon t_B^4}$ fits in the first term. Use [the conditional comparison (2)](WILSON_AVERAGED_WILSON_SPECIFICATION.md#proof), then (4), and add back the probability of $\chi<1$. With $d$ the optimal alignment distance this yields
$$
 \begin{aligned}
  V^{-1}\sum_{z\ {\rm tested}}\nu\{d(z,z')>\epsilon l\}
                             &\le B^{12} r^4 U_j .                  \tag{5}
 \end{aligned}
$$
In fact $C(1+B^3)L^4 d_\Lambda(\nu)$ is covered, and only a fixed number of scalar curl differences is needed for each displacement. The same estimate holds for the event that a single normalized curl in the working gauge at $z$ differs by more than $l$ from the average of its four incident translates, with the cutoff one. This proof of (5) works for arbitrary subsets of tested centers and needs no factor for the number of possible displacements.

## 4. Absolute readings

In [the penalized Gram estimate (2)](WILSON_PENALIZED_GRAM_TEST.md#1-claim) take threshold $a=E/4$ and transition length $l=t_B^2$. We have $a\ge4l$ and $e^{-a/l}\le e_0$ for sufficiently large $B$. Use (5) in all its output volumes with
$$
                h=B^{12}r^4 A_j e_0,\qquad A=B^{12}r^4 A_j .
$$
Here it matters that (2) was imposed for arbitrary laws on all the quotient geometries and that (5) used only this **previous** induction step. The input radius cost in the signed comparison is $O(r/M)$ since the angular mark uses its own small cube. Hence on the input law
$$
                 V^{-1}\sum_z\nu\{|X(z)|\ge E/4\}
                              \le B^{16} r^4 U_j .                   \tag{6}
$$
This use of output tori is local to each polynomial and each value of $B,r$. No input-torus diagonal positivity or equality of pressures for twisted and untwisted finite systems has been assumed.

## 5. All points of the next cube

Fix the target side $D\le L_{j+1}$. Use a **single** working section for it from (3) with $r=D$ and enough room for all deterministic recovery collars. Its failure to have $\chi=1$ has averaged cost at most $B^5 D^4 U_j$. In this section for each dyadic $1\le r\le2D$ consider the normalized curls $r^2(d M_{\log_2 r}a)_f$ on the required collar of size $C D$. Each has first spatial differences bounded by $C B^{23\xi/2}/r$ by the third differences of the filter applied to the primitive. Use a lattice net of mesh $\max(1,\lfloor r/B\rfloor)$ in this collar, enlarged by the mesh when needed. There are at most $C B^4(D/r)^4$ points. If the mesh is one use every point. Otherwise the rounding error costs at most $C B^{-1+23\xi/2}$.

At each net point impose (6) with $|X|<E/4$ and the good events of (3)–(5) at the **matched length $r$** for the four incident translates. The averaged cost per point is at most $B^{17}r^4 U_j$, using (4) for that working cube. These events suffice to bound the individual normalized curl in the large section there by $E/2$ for large $B$. To verify this, in the matched section the incident average is within $o(1)$ in norm of the local reading, and each tested curl differs from the average by at most $l=o(E)$. Compare the individual curl also in the small reading cube without averaging, by the same deterministic change of frame. Use this small cube as a common comparison for the section of the whole target, in which it has room as well. Both transitions preserve lengths up to $C B^{-1+24\xi}$. This argument avoids any alignment of the two large sections over an entire target cube.

Sum over the net, the finite orientations and the $O(1+t_B)$ dyadic levels. All offsets of the net translate with the target, so the averaged estimates just proved apply to each. The total cost, including the large section, is bounded by $B^{30}D^4 U_j$. The factor $r^4$ in (6) cancels the inverse fourth power in the count of points. Thus there is no repeated multiplication by the **whole** maximum volume of the previous level. Outside the exceptional set all the required normalized curls in the one working section are at most $E$. By [primitive recovery (2)](WILSON_RECOVERING_PRIMITIVES.md#1-statement) the target has a rooted section with both scaled sizes summing to at most
$$
           C\log^6(2D)(B^{\xi/4}+4B^{-1+23\xi})\le B^{\xi/2}.
$$
Indeed $6\delta<\xi/4$ and the smallness conditions of that calculation hold. This proves (2) at $j+1$ since $30<100$. The proof uses absolute bounds for every induction step, including the comparison as the output periods tend to infinity at that fixed step.

The same reasoning at one prescribed point gives an averaged upper probability $B^{30}D^4 U_j$ for exceeding $E$ in an interior normalized curl of a target section at length $r\le 2D$ and sufficient margin, counting the failure of the target section as well. Use its restriction to the small reading cube for the final transition. Only the chart assertion (1) is needed for the application below.

