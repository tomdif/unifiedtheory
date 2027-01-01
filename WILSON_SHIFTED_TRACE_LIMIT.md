# A joint limiting energy and spatial momentum list for periodic Wilson integrals

26 December 2026 · Conditional proof for review · [Balanced refinement](WILSON_PERIODIC_MEASURE_LIMIT.md) · [Rectangular limits](WILSON_PERIODIC_TRACE_LIMIT.md) · [Actual momenta](WILSON_TIGHT_LATTICE_MOMENTA.md)

## 1. Controlled lattice geometries

Use the bare sequence and length convention of the balanced refinement result, $q(B_n+h_0)-n\to u$, $B_n\to\infty$, $d=2^n$. Use the original positive isotropic $SU(2)$ Wilson measure with probability Haar, and the same bulk subtraction by $f_{B_n}^\infty$ as in [the pressure result](WILSON_UNIFORM_BULK_LIMIT.md). We assume all analytic estimates of that construction. No spatial translation is applied to a blocked transfer.

There is a unique joint list for each real positive spatial triple $X$,
$$
       \big\{(\eta_j(u,X),k_j(u,X)):\eta_j>-\infty,\quad
                                         k_j\in\mathbb Z^3\big\},     \tag{1}
$$
with finite multiplicities at each finite exponent, ordered by nonincreasing exponent and unordered within ties. The $\eta_j$ are precisely those of the bulk-subtracted rectangular limit. When $N_i/d\to X_i$, $s/d\to t>0$ and the integer closing shifts $v_i$ obey $v_i/N_i\to\theta_i$ on $\mathbb R/\mathbb Z$, one has
$$
 \boxed{\displaystyle
   e^{-s\prod_i N_i\, f_{B_n}^\infty}
               \operatorname{Tr}\big(T_{\mathbf N,B_n}^{\,s}\,\mathcal U_v\big)
    \longrightarrow
     Z_u(X,t;\theta)=\sum_j e^{t\eta_j(u,X)}
                                      e^{2\pi i k_j(u,X)\cdot\theta}.} \tag{2}
$$
Here $T$ has the original partition normalization and $\mathcal U_v$ translates on the spatial slice. Use a consistent convention for the sign of the closing translation. Reflection of one coordinate reverses its momentum. In particular (2) is real and nonnegative. The limit is continuous jointly with $u$, the lengths and the three shift fractions, and strictly positive as shown in §5. The convergence is uniform on compact sets in the sequential sense, allowing arbitrary rounding and all shifts at once.

For a finite group of levels separated from the other exponents at the limit, the multiset of actual centered lattice momentum indices on the corresponding group is **eventually exactly the multiset in (1)**. This is stronger than a statement on residues at fixed denominators. In the units of (2) the corresponding physical wave vectors tend to $(2\pi k_i/X_i)_{i=1}^3$. It is solely a statement at bounded energy and fixed shape. The number of levels in the group does not grow with the mesh.

## 2. A fixed sheared torus in the balanced argument

Allow a period group $L\subset\mathbb Z^4$ of full rank, specified by four independent integer columns generating $L$, with
$$
 m(L)=\min_{0\ne w\in L}\|w\|_\infty,\qquad V(L)=[\mathbb Z^4:L].
$$
The integral $Z(L,B)$ is taken on the finite quotient with the original coordinate plaquettes. One has $m(2^k L)=2^k m(L)$ and $V(2^k L)=16^k V(L)$. We claim, under the indicated estimates, that [the balanced theorem (1)](WILSON_PERIODIC_MEASURE_LIMIT.md#1-statement) holds for any fixed finite list of such $L$ with $\sum a_L V(L)=0$.

Here are the geometric checks needed in the proof. It is enough to stop at large remaining $k$, so only the lower bound $m(2^k L)\gg C_*t_k$ and its earlier analogues are needed. In particular the final unit quotient itself need not admit an ordinary transfer in any particular direction.

* The distance between quotient points is the minimum cover maximum-distance between their lifts. Every radius-$R$ ball has at most $(2R+1)^4$ sites. If $4R<m$ it has a canonical lift about a chosen center with all internal distances unchanged. Kernel sums over translated images are bounded by the full exponential cover sums. A nonzero image of a fixed small patch has separation at least $m$ minus the patch diameter. All regular clamping and completion tests use the cover about their anchor, with the quotient field lifted there. A comparison at a distance capped by a small fraction of $m$ thus uses embedded cubes with the same collar and winding errors as before.
* The $2^4$-site cells of the step $2L'\to L'$ are defined by writing a site as $2y+\xi$, $\xi\in\{0,1\}^4$. These data are unique on the quotient with $y$ taken modulo $L'$. Projection halves distance up to one tick. There are exactly 16 sites and the prescribed 15 tree links in each cell, with the other 49 links assigned by base. Tree Haar factorization is unchanged. The deterministic identities, including the signed transfers of local prices, are identities on the cover summed over the quotient. A translation permutes every anchor sum. There is no averaging over distinct global torus shapes in the hypercubic symmetrization of the **local** formulas.
* The exterior repair and the artificial cuts around the prescribed centers use only embedded balls of fixed radii, neighborhoods and unions of those balls. The boundary of a union is covered by the contributing boundaries, including across the period identifications. All exponential summations and localizations of Hessians use the cover upper bound on ball volume and local embedded comparisons. The uniform convexity estimates with excluded regions work with any subset of active cells. Freezing a small active patch uses its unique lift with the prescribed boundary; freezing comparisons on the entire quotient use the same finite sum and uniform row bounds. No tensor product of four independent periodic intervals is used for these estimates.
* In [the positive representation](WILSON_RADIAL_EXTENSION.md), footprints have the inductive ball covering and diameter estimates in §4 there. A wrapping set can still be covered by the same number of projected balls. The entire history entering a small term of grade at most the fixed cutoff embeds at the indicated levels by the margins and projection bound. The small-term scalar is therefore the common cover scalar. Large wrapping retained families enter the finite positive sum, with their majorant and exclusion based only on incidence and the same packing estimates. There is no need for the **exact cylinder** comparison or for rectangular cut-and-paste of a long ring.
* At fixed remaining depth the quotient, the cell assignment and every finite-grade discrete list are fixed just as in [§2.1 of the balanced proof](WILSON_PERIODIC_MEASURE_LIMIT.md#21-fixed-discrete-lists). Use a fixed choice of lift or tie-breaking where required. Threshold avoidance can include all integer period matrices, a countable collection. For active integration variables the changes to physical links and the null-set argument use the cell factorization already checked. The regular transport on the cover and its linearized small terms are identical. The tails of unbounded retained grades are removed **after** fixing this quotient and $k$.

Thus the same argument as in §§3–6 of the balanced proof gives the limsup error
$$
       C_D\sum_L |a_L| V(L)16^k e^{-D t_k}\longrightarrow0
$$
for approximation by converged finite-depth quantities at remaining $k$, choosing $D\kappa>\log16$. This proves the claim by the same Cauchy argument. In particular, for a fixed nonsingular matrix $M$ of dyadic rational columns, the quantity
$$
 \log Z(dM\mathbb Z^4,B_n)-d^4|\det M| f_{B_n}^\infty                 \tag{3}
$$
has a finite, sequence-independent real limit. Indeed compare to the unit cube with weight $-|\det M|$, clear the denominators by a common $2^r$ and use index $n-r$ and parameter $u+r$. Restore the convergent rectangular unit-cube excess. This proves convergence at fixed dyadic data, without a uniform estimate in the denominator.

## 3. Identifying all joint exponents

At dyadic lengths and dyadic shift fractions use the three axial spatial periods and the time column $(t,\theta_1X_1,\theta_2X_2,\theta_3X_3)$ in (3). This identifies (2) uniquely there. Work first with each fixed dyadic triple of fractions. On the grids with periods divisible by their respective denominators the uniform continuity estimates in [the rational reading §§2 and 6](WILSON_SHEARED_PERIODS.md#2-limits-at-rational-translations) apply. When varying the $i$th length with fixed fraction $p/q$, the new clock has length $X_i/q$, and the new spatial lattice has a generator of duration $qt$ with shifts in the other two directions. Drop the unitary closing at an earlier $X_i/q$ clock, then the other shifts at clock $qt$, to bound by a rectangular trace. Thus the dyadic identification extends uniquely to all positive lengths on compatible grids. All these comparisons use the same $B_n$ on the auxiliary rectangles.

Now take **arbitrary** grids approaching a fixed shape and integer translations approaching given fractions. The finite-energy bound [on actual indices](WILSON_TIGHT_LATTICE_MOMENTA.md#1-statement) gives equicontinuity in the fractions. In fact each bounded energy cutoff contains only boundedly many states with bounded indices, uniformly on compact lengths. For the remaining states one may use
$$
    \sum_{E_{j,n}>R} r_{j,n}^{t_n}
           \le e^{-(t_n-w_n)R} r_{0,n}^{t_n-w_n}
                                        \sum_j r_{j,n}^{w_n}
$$
with $t_n=s/d$, $w_n$ near $t_n/2$ and $r_{j,n}$ the actual entries after bulk subtraction in units $d$. This tends to zero uniformly as $R\to\infty$. Hence every subsequential reading of the translated traces on a fixed limiting shape comes from some joint labeling by bounded integers on finite clusters, by compactness in the countably many finite indices. It is continuous in the fractions.

There is a rounding issue. On the original grids a desired nontrivial fixed fraction may **never** be an available translation. We first obtain the unique continuous answer on grids with all three spatial periods divisible eventually by every fixed integer (impose the divisibilities slowly). On these grids every subsequential reading agrees with the unique dyadic one on a dense set and therefore everywhere. Next take any fixed rational fractions on grids with their denominators dividing the respective lengths. Compare to neighboring grids of the preceding highly divisible kind using the width-as-clock bound for each **fixed** denominator. This identifies the same continuous answer on all compatible grids. Section 4 gives the extra argument for grids that are not compatible.

## 4. Rounding by diagonal clocks

### 4.1 A unit translation on a diagonal spatial slice

Take axes $e_+=(1,1),e_-=(1,-1)$ in a coordinate plane of the original lattice. Use a spatial period $L e_-$ with an arbitrary additional transverse translation $b$ in the remaining coordinate pair. Let $L$ be even, comparable to $d$, with the other two periods also comparable to $d$. Write $P$ for the positive two-height diagonal transfer along $e_+$ with this spatial identification and the true bulk removed, and $W$ for translation by $e_-$ on the wall. The diagonal construction applies with the spatial skew: the reflection in a height wall fixes all spatial identifications, and the Gaussian assigned to a bisected chord is transported by the same translation as its endpoints. In particular $P$ commutes with $W$. Write $\mu_j\ge0$ and $\chi_j$, $|\chi_j|=1$, for their simultaneous eigenvalues, omitting the null space. We claim
$$
            \sum_j\mu_j^U|1-\chi_j|\longrightarrow0
                                \qquad (U\asymp d).                   \tag{4}
$$
Here $U$ may also be half integral. The group generated by $W$ need not have order $L$.

Here is the proof, including the changes from [the fixed-list comparison](WILSON_TIGHT_LATTICE_MOMENTA.md#3-a-test-at-any-divisor-of-half-the-width).

* Unshifted diagonal traces at any fixed positive aspect are bounded by a constant. With the spatial skew, reflect to exchange the diagonal axes and drop the resulting time closing. For two ordinary diagonal periods reduce to the smaller equal pair by monotonicity of log per site and use the axial rectangular bound as in [the integer comparison §2](WILSON_TIGHT_LATTICE_MOMENTA.md#2-comparisons-at-integer-ticks). This works also at earlier integer clocks. It gives uniform bounds and Lipschitz estimates in the clock in physical units for shifted traces. With transverse shifts on both generators, first drop the entire time closing and then the spatial skew in the other reading.
* Run the integer loop of [the fixed-list comparison §3](WILSON_TIGHT_LATTICE_MOMENTA.md#3-a-test-at-any-divisor-of-half-the-width) **in the diagonal coordinates** at step one. Its intermediate columns are $(t,a,Y),(0,x,S)$ with $Y,S$ transverse translations. In a crossing at ratio $r=\ell/m$ the columns become $(t-a,0,Y),(-a/r,x-a/r,S)$. In original coordinates the auxiliary directions $e_++e_-$ and $e_+-e_-$ are the axial vectors $(2,0)$ and $(0,2)$. The auxiliary axial spatial period is $2mt$ with a fixed transverse skew $mY-\ell S$. The axial clock changes from $x/m$ by $-2a/\ell$, with the same closing. These are ordinary axial tick lengths. The counts use the actual quotient, with twice the planar area of the diagonal coordinate parallelogram. There is no replacement by a lattice with half the sites. The absolute comparison at each fixed ratio follows by the ordinary transfer in that axis and the earlier-clock bound after dropping both closings. Swapping the diagonal axes and reflecting the new spatial one to restore the sign of $a/r$ maps $(Y,S)$ to $(S,-Y)$. These are signed coordinate permutations in the original plane. Choose the parity of the number of crossings even: increasing $i$ by $m^2$ and decreasing $j$ by $(m+1)^2$ in the loop changes the parity and remains possible for all sufficiently large $L$ at fixed $m$. Thus the final transverse data are identical up to simultaneous sign, removable by reflecting both transverse coordinates.
* Apply the loop to $F(k)=\operatorname{Tr}(P^L W^k)$, with initial $(Y,S)=(0,b)$. Work without normalization. The unshifted term is bounded above and $|F(k)|\le F(0)$, and $F(-k)=\overline{F(k)}$. The comparison gives $|F(m+1)-F(m)|\le C/m+C_m/d$ for each fixed $m\ge4$. Hence the Fejér argument gives $\chi_j\to1$ for **every** sequence with $\mu_j^L$ bounded below by a positive constant. No lower bound on the full diagonal trace is needed. The positive earlier-clock bound implies that a term $\mu_j^U$ bounded below also has $\mu_j^L$ bounded below. And $\sum_{j\ge J}\mu_j^U$ tends uniformly to zero as $J\to\infty$ in decreasing eigenvalue order, by applying the earlier-clock estimate at a clock near $U/3$. This proves (4).

### 4.2 Changing an incompatible width

Take an axis of original spatial width $N$, the other two spectator periods fixed in ticks, with their arbitrary closing shifts $b$. Let $N'$ differ from $N$ by a bounded **even** number, both tending to the same length $X$ after division by $d$. Fix a desired fraction $0\le\theta<1$ in that axis. For any integer $l\ge2$ take an even clock $s$ approaching $(l-\theta)X$ in physical units and use the exact columns
$$
                         (s,lN-s,b),\qquad (0,N,0).
$$
The tested fraction tends to $\theta$. For the neighboring rectangle use $N'$ instead of $N$, leaving $s,b$ unchanged. Subtract $l$ copies of the second column from the first. In both readings the diagonal spatial period is exactly $(s,-s,b)$. The other column has diagonal clock $N/2$ and closing $-N/2$ along $e_-$, or the corresponding pair at $N'$. The clocks have the same parity of height.

The difference of these two traces tends to zero. For even $N$ this follows by the clock Lipschitz bound at fixed closing and (4) for the bounded integer change of closing. For odd $N$ use the one-strip polar calculation of [the integer comparison §2](WILSON_TIGHT_LATTICE_MOMENTA.md#2-comparisons-at-integer-ticks) with the same spatial skew. More explicitly the odd-height closing after removing the integer pairs of strips is a fixed identification between the two wall types followed by a power of $W$. Between the two readings that power changes by $-(N'-N)/2$. In the trace of $P^U VJ$ use cyclicity to put this additional translation adjacent to $P^U$ on its own wall, using covariance of the identification under wall translations. The remaining operator has norm at most one, so (4) bounds the difference also in this case. Changes in $U$ at fixed identification cost $O(|N'-N|/d)$ by the same spectral power bound.

Consequently the limiting readings on two such neighboring widths agree at clocks $(l-\theta)X$ for every integer $l\ge2$, using equicontinuity in the closing fractions. This determines agreement at **all** positive clocks. Along any joint subsequence extract the bounded momentum labels at each finite level on both shapes. Their ordinary limiting exponents agree. Group the difference of their translated traces by distinct exponents. Divide the zero equality at the displayed clocks by the largest exponential and let $l\to\infty$. The corresponding coefficient is zero by the earlier-clock tail bound. Subtract and continue to identify each coefficient. This reasoning allows arbitrary converging transverse translation fractions and does not require the remaining periods to satisfy any divisibilities.

Now take target fractions with odd denominators. In each axis choose a neighboring width of the same parity divisible by the desired denominator, changing the width by at most twice that denominator. The preceding argument, one axis at a time, reduces these readings to compatible ones. Fractions with odd denominators are dense. Equicontinuity in the shifts proves (2) on all grids, by first approximating a desired fraction by this fixed dense set and only then taking arbitrarily small approximation error.

Finally the coefficient at any distinct exponent, viewed as a function of $\theta$, is uniquely determined by (2) by the same large-clock extraction. Its Fourier coefficients are the multiplicities of the integer momenta. Since the actual lattice indices in any separated finite cluster range over a fixed finite set, any failure of eventual equality would give a subsequential labeling contradicting this identification. Continuity in all the real parameters follows by the same diagonal choice as [the rectangular proof §2](WILSON_PERIODIC_TRACE_LIMIT.md#2-from-dyadic-lengths-to-arbitrary-lengths), since the proof applies to every converging parameter sequence. In particular the finite multisets are locally constant on a neighborhood separating the chosen cluster, even as $u$ varies. This follows also by approximating any converging sequence of such parameters by their fine grids after the finite cluster identification.

## 5. All vacuum momenta vanish, even at a multiple top

Fix $u,X$. Let the largest limiting entry have multiplicity $M$. The finite transfer divided by its top eigenvalue and raised to $d$ ticks is a nonnegative self-adjoint contraction $K_n$ with a nonnegative integral kernel on the slice. Work on the real space. Its first $M$ eigenvalues tend to one, and the rest are bounded above by a constant $q<1$. Let $\Pi_n$ be the corresponding leading projection. For real $f$ in this $M$-dimensional space,
$$
 (1-q)\|(1-\Pi_n)|f|\|_2^2
    \le \|f\|_2^2-\langle |f|,K_n|f|\rangle
    \le \|f\|_2^2-\langle f,K_n f\rangle
    \le o(1)\|f\|_2^2 .                                               \tag{5}
$$
The first inequality uses the spectral bound and the second uses positivity of the kernel. Thus the leading space becomes closed under taking absolute values in the following precise limiting sense.

Choose an orthonormal real basis and write $F_n$ for the column of its $M$ functions evaluated at a point of the slice. On the unit sphere of $\mathbb R^M$ take the image of $|F_n|^2$ times slice measure by $F_n/|F_n|$, ignoring zeros. The measures have mass $M$ and second moment matrix $I$. Extract a weak limit $\nu$ on this compact sphere. Given any real vector $v$, project $|v\cdot F_n|$ onto the basis, whose coefficient vector is $\int w|v\cdot w|\,d\nu_n(w)$. By (5) the limiting vector $b(v)$ satisfies
$$
                  |v\cdot w|=b(v)\cdot w\qquad(w\in\operatorname{supp}\nu).
$$
Indeed the integral of the squared error is zero and its integrand is continuous. Take $M$ independent support points $w_i$, which exist by the second moment. Any support point $w=\sum a_i w_i$ obeys $|\sum a_i y_i|=\sum a_i |y_i|$ for **all** real $y_i$, by choosing $v$ with $v\cdot w_i=y_i$. Each $a_i\ge0$ and at most one is nonzero. The unit norm forces $w$ to be one of the $w_i$. The identity second moment then makes them an orthonormal basis with unit masses.

The translation operators on the leading spaces preserve the sphere measures because they act on the slice by measure-preserving transformations. By (1) and the finite cluster identification, their real orthogonal representations can be written in a fixed block basis of trivial characters and conjugate pairs, with the same integer labels for all sufficiently fine lattices. Use this basis above. Each real fraction of a translation is a limit of such orthogonal matrices, by rounding its displacement. It therefore permutes the finite support of $\nu$. A continuous circle action on a finite set fixes each point. The points span the space, so the representation is trivial. This applies in each axis. It proves that all $M$ momenta are zero. It does **not** show $M=1$.

For fixed fractions $Z_u(X,t;\theta)$ is analytic in $t>0$ by the normally convergent power sum. After division by $e^{t\eta_0}$ it tends to $M>0$ at large $t$. A zero at some $t_0>0$ is impossible. Indeed the finite [return comparison (A3)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift), in multiplicative form, gives for $0<r<t<t_0$
$$
   0\le Z_u(X,t;\theta)
     \le Z_u(X,t_0;\theta)^{(t-r)/(t_0-r)}
                Z_u(X,r;0)^{(t_0-t)/(t_0-r)}.
$$
Use fixed spatial shifts in ticks for each mesh and round all clocks to even ticks. The same linear bulk term cancels. A zero would force vanishing on an open interval, contradicting analyticity and the positive large-time limit. This proves strict positivity and allows passage to the real log for **all** translations.

The positive result is still for a periodic thermal family. The argument gives neither reflection-positive local Schwinger functions on $\mathbb R^4$ nor a lower bound on the first positive energy uniform as $X$ grows. In particular translation invariance of every limiting vacuum vector cannot replace a proof of uniqueness.

