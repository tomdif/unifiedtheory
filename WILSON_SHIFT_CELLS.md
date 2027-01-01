# Thermal momentum cells forced by the selected continuum spectrum

31 December 2026 · Conditional theorem and source audit · [One shift](WILSON_ONE_SHIFT.md) · [Chambers](WILSON_CONTINUUM_BRIDGE.md) · [Earlier cell test](WILSON_OCCUPIED_MOMENTA.md) · [Exact checks](scripts/check_wilson_shift_cells.py) · [Record](data/wilson_shift_cells.json)

A second spatial difference along each axis makes the two-word estimate of [the one-shift argument, §4](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements) integrable over **all spatial displacements**. This gives control on individual cells of the actual momentum lattice. It also gives a gap test that allows many occupied thermal momenta, including some with no common nonidentity shift fixing them.

The argument concerns the thermal sum over columns. The [earlier result](WILSON_OCCUPIED_MOMENTA.md) sought occupation in typical individual columns under additional inputs. The present implication uses no short-pressure estimate, bounded approximation of the cutoff fields, vacuum clustering, or assumption that the thermal ground probability tends to one.

## 1. Gap test

Use the same fixed retained defining $SU(2)$ family and its accepted reconstruction as in [the continuum bridge](WILSON_CONTINUUM_BRIDGE.md#2-what-the-local-source-supplies). Section 2 spells out the sources used. Let $L=PD$ ticks, $P$ the physical period and $D$ ticks per unit. Use the actual coefficient on that cube, then the retained mesh limit followed by the retained period limit. Write $Q$ for the ordinary transfer in Perron units, $z=\operatorname{Tr}Q^L$, and take $J=I$ or the neutral center projection. On the positive spectrum use a common eigenbasis for $Q,J$ and spatial translations. Denote eigenvalues and labels by
$$
 \lambda_j>0,\quad j_J\in\{0,1\},\quad m_j\in(\mathbb Z/L)^3,\qquad
 p_j=\lambda_j^L/z,\quad E_{ij}=D\log(\lambda_j/\lambda_i).
$$
The phase for translation through $h$ ticks is $\exp(2\pi i m_j\cdot h/L)$. Use the subprobability
$$
             \pi_J(C)=\sum_{j:m_j\in C}p_j j_J .
$$
All complements below are within the finite momentum group. The spatial momenta of transitions are $k_q=2\pi q/P$, with $q=m_i-m_j$ reduced to the principal representatives modulo **$L$**.

Let $0\le u<\alpha<\beta<v$ be fixed and $B=\{k:\alpha<|k|<\beta\}$. Write $m_{\rm sel}$ for the bottom of the physical spectrum off the selected vacuum. If
$$
                    m_{\rm sel}<\sqrt{v^2-\beta^2},                      \tag{1}
$$
then all but a fraction tending to zero of the cells $k_q\in B$ admit a pair $i,j$ in $J$ with $m_i-m_j=q$ and $u<E_{ij}<v$. More strongly, for **any** two sets of momentum labels $C,S$ with
$$
                \pi_J(C^c)=o(1),\qquad \pi_J(S^c)\le e^{-vP},            \tag{2}
$$
one can require $m_j\in C$ and $m_i\in S$ as well. The sets and successful indices may vary with both cutoffs. The conclusion holds on the same indices where (2) holds, with the ordered quantifiers below.

Consequently, if an asymptotically positive fraction of those cells is missing from $S-C$ under (2), then
$$
                \boxed{\displaystyle m_{\rm sel}\ge\sqrt{v^2-\beta^2}.}   \tag{3}
$$
For example, it suffices that $|S-C|=o(P^3)$. One may take $C=S$ when $S$ alone satisfies the exponential bound. It suffices to have a fixed missing fraction $\epsilon>0$ at arbitrarily large retained $P$ and arbitrarily late retained $D$ there, with the first error in (2) bounded by some $\eta_P\to0$ at those successes. In particular the conclusion needs no comparison of separately tuned boxes. This is an implication. Neither (2) with the missing cells nor a Wilson gap is established here.

## 2. Audit of the continuum inputs

Paths below refer to the [pinned source](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission). Take the same `Spec.Final`, its `EveryPhase.Almanac` and its accepted witness throughout.

* `F.room.ordered.reads` in `YM/Extraction/Limits.lean` covers every compact smooth test in the separated configuration space. For each fixed support, `Order.limits` in `YM/Extraction/Orders.lean` gives convergence along the common mesh sequence at each suitable period, then convergence along the retained periods. This stronger input matters for the compact-uniform argument in §4. `F.room.kernel` supplies continuity, homogeneity and reflection positivity. The actual finite field locality, orientation, reality, gauge invariance, normalization and cut rules used below are as in [the bridge, §§2–3](WILSON_CONTINUUM_BRIDGE.md#2-what-the-local-source-supplies).
* The diagonal-plane positivity needed for [neutral comparison](WILSON_NEUTRAL_AUDIT.md#4-rotating-a-marked-twist-in-the-limit) uses rotations on **quotient** fields. `F.phase.transport.spots` and `motion` give `Rotation.Laws` and `Rotation.Oriented` in `YM/Euclid/Stress.lean`. `ClassWords.transported` in `YM/Euclid/OtherPlanes.lean` applies to the same hierarchy, which respects its own null space. To check the adjoint take the orthogonal rotation $K$ sending $e_0$ to $(e_0-e_b)/\sqrt2$. Conjugating time reflection by $K$ exchanges $e_0,e_b$, precisely the signed permutation in $\Theta_0 R_b$ for $R_b e_0=e_b$, $R_b e_b=-e_0$. By `Laws.group`, `real` and `signed`, conjugating the label reflection gives that same signed action followed by complex conjugation. List reversal is unchanged. `axis_at` and `read_lift` identify the resulting test with its original labels. Finite sums pass to compact separated smearings by continuity and positive distance to the reflecting plane. This does not require a nonsigned rotation law for the bare lattice cylinders. Ordinary comparisons with $J=I$ skip this neutral step.
* For [one shift, §4](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements), `F.phase.phase.still` in `YM/Phase/Mixture.lean` supplies stationarity under spatial translations on the original time ground space. A signed quarter turn identifies the two ordinary chambers on their dense spans. The differenced estimate in §3 below avoids needing a stationary limit for the distant term.
* `EveryPhase.reaches` in `YM/EveryPhase/Projection.lean` makes each almanac isometry onto. `Attachment.acts`, `YM/Heat/Lift.lean` (`unit` at time coordinate zero), and `bHeat_pair` identify spatial translations and Euclidean time with physical translations and $e^{-tH}$ in every chamber. In particular each chamber heat spectrum equals its actor's heat spectrum. `FieldCore` in `YM/Next/BOUNDARY/Core.lean` includes `spectral` and `forward` for each actor. The Poincaré action and `Action.placed` in `YM/Fields/Spectrum.lean` give Lorentz covariance of the diagonal measures. These facts apply before imposing any common spectral lower bound.
* The [packet adapter](external/yang_mills/EnergyWindow.lean) supplies a nonzero finite-energy packet for the accepted selected theory. `Selection.Certificate.heat` supplies selected vacuum simplicity as in [the bridge, §7](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states). The packet's lower endpoint depends on the packet. The new cell argument below is a mathematical proof using these upstream results, without a fresh Lean replay of their composition.

## 3. A summable finite correlation estimate

Let $A$ be a finite combination of compact independently smeared primary words, mutually separated within each word, with free positive-time margins. Denote by $U_b$ translation by **one physical unit** along spatial axis $b$, and put
$$
                    G=\prod_{b=1}^3(1-U_b)^2 A .
$$
Let $F$ be the corresponding kernel in a slab of $wD$ ticks, $w$ a fixed integer. All cutoffs use this fixed smearing, including the factors $D^{-4}$ for each independent occurrence. Use free collars, so null eigenvectors of the full transfer give zero rows and columns. The insertions commute with $J$ on the gauge-invariant space. Define
$$
 x_{ij}=p_j i_Jj_J\lambda_j^{-2wD}|F_{ij}|^2,\quad
 C_J(h)=\sum_{ij} x_{ij}\exp(2\pi i(m_i-m_j)\cdot h/L).
$$
Here $C_J(h)$ is the reflected pair at zero extra time gap with the second word displaced by $h$ ticks. With $r=\|h\|_{\rm circ,\infty}/D$, one has on the retained tails
$$
                          |C_J(h)|\le C_A(1+r)^{-4}.                      \tag{4}
$$
This holds for every $h$, including nonintegral physical displacements. The constant can depend on the fixed smeared words. For bounded $r$ use $|C_J(h)|\le C_I(0)$ and ordered convergence.

For large $r$ take a maximizing axis $b$ as clock, temporarily omitting the $(1-U_b)^2$ factor on each side. The other differences are part of two fixed compact patterns in $b$ slabs of common integer width $w'$. Choose fixed margins also for the finitely many extra translations below. As in [the transverse cut proof](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements), the two complementary gaps $s,d'-s$ in physical units are at least $r-2w'$, with $d'=P-2w'$. For the neutral case pair the two twists differing in bit $b$. The other twists are static in this clock and the paired closing is a positive commuting projection times two. Place all transverse seams away from both patterns. The closing in the $b$ direction can be kept in a common exterior gap. Thus translating the first and second slabs by $a,c\in\{0,1,2\}$ changes just the gap $s$ to $s+c-a$ up to a choice of sign. This works simultaneously for all nine terms. The unchanged kernels for the two slabs need not be bounded uniformly in the mesh.

In a common eigenbasis with the closing projection the free weight is
$$
      W(s)=\kappa_i^{sD}\kappa_j^{(d'-s)D},\qquad
      t=D\log(\kappa_i/\kappa_j).
$$
The eigenvalues are positive on this list since the gaps are free. The absolute weight after differences is
$$
 W(s)|(1-e^t)^2(1-e^{-t})^2|
 \le \max(W(1),W(d'-1))\,e^{-(r-2w'-3)|t|}|t|^4 .
$$
Here $|(1-e^t)^2(1-e^{-t})^2|=e^{2|t|}(1-e^{-|t|})^4$. The resulting bound is at most a fixed multiple of $(1+r)^{-4}(W(1)+W(d'-1))$ for $r\ge 4w'+8$. For slab entries apply $2|X_{ij}Y_{ji}|\le |X_{ij}|^2+|Y_{ji}|^2$. The two endpoint weights give the four short reflected autocorrelations. Each has fixed shape after translating the whole reflected pair, now with equal transverse positions. In the neutral case move the cuts outside that one compact pattern, sum the paired closings, and use the fixed-word rotation comparison of §2 to bound by the ordinary reflected value up to a vanishing error. This is exactly the recentering argument of [one shift, §4](WILSON_ONE_SHIFT.md#4-a-distant-correlation-from-fixed-measurements), applied after the scalar estimate. The bound involves only finitely many ordinary compact tests. This proves (4).

The same argument applies with $G$ replaced by $p(T)G$ for any fixed polynomial $p$, where $T$ means a one-unit forward time shift. Use one slab enlarged by $\deg p$ physical units. The weights become $x_{ij}|p(e^{-E_{ij}})|^2$, since shifting the insertion by $n$ physical units adds $Q^{nD}$ on the left and $Q^{(\deg p-n)D}$ on the right. The slab normalization cancels the common power on the right.


## 4. True momentum cells through Fourier inversion

For any continuous $b$ on $[0,\infty)$ with support compactly inside $(e^{-v},e^{-u})$, define
$$
    M_{J,b}(q)=P^3\!\!\sum_{i,j:\,m_i-m_j=q} x_{ij}|b(e^{-E_{ij}})|^2 .
$$
For the ordinary chamber let $\mu_G$ be the joint spectral measure on energy and physical momentum for $[G]$, with the spatial sign convention of $C_I$. Then the spatial marginal of $|b(e^{-E})|^2d\mu_G$ has a continuous density $g_b(k)$ relative to $d^3k/(2\pi)^3$. Uniformly on cells in any fixed compact momentum box, in the ordered limits,
$$
 \begin{aligned}
           M_{I,b}(q)&=g_b(k_q)+o(1),\\
  \tfrac18 g_b(k_q)-o(1)&\le M_{J,b}(q)\le g_b(k_q)+o(1).
 \end{aligned}                                                          \tag{5}
$$
The same conclusion holds for polynomials $b$ with the finite expressions evaluated literally, including at negative signed differences.

**Compact convergence.** For a polynomial use the time-shifted word in §3. For ordinary correlations the lattice samples converge uniformly on bounded sets of physical displacements to the continuous chamber pairing, in the ordered sense. To see the uniformity, fix one joint collection of labels and a compact support contained in the separated configuration space with all the required translated products in its interior. Reflection puts the two words on opposite sides, with positive separation. Their translated tests form a compact family in the Fréchet space of smooth functions supported on that compact set. At each sufficiently large fixed period the ordinary smearing functionals are continuous finite sums and converge pointwise on this space along the mesh order by `Order.Ordered.reads`. Uniform boundedness gives equicontinuity, hence uniform convergence on the compact family, and continuity of the fixed-period limit. Apply the same argument to those limits along the retained periods. Translations by grid vectors in this bounded range agree with translating the test for all sufficiently large periods. No rate in either limit is used.

For the neutral case there is a common modulus of continuity in the limit. Indeed the grid correlations are Fourier transforms of nonnegative weights bounded termwise by their ordinary versions. Thus
$$
 |C_J(h)-C_J(h')|^2
 \le 2 C_I(0)\big[C_I(0)-\Re C_I(h-h')\big]
$$
also for the polynomially shifted word. Along any sequence on which the required ordinary errors vanish one may extract a subsequence converging locally uniformly on the increasingly fine grids to a continuous function $c_J(x)$. For the comparison use all finite combinations of spatial translates of the fixed word at positions on the countable union of the retained physical grids. Every finite list lies on all sufficiently fine grids by nested divisibility. The local neutral comparison of §2, applied to these combinations at zero extra gap, gives
$$
                         c_I/8\preceq c_J\preceq c_I
$$
in the sense of positive-definite kernels, first on a countable dense set of positions and coefficients and then everywhere by continuity. More explicitly, if (5) failed in an ordered limit, choose successively larger bad periods and arbitrarily late bad meshes imposing the ordinary compact errors on growing balls and the first finitely many of the countable neutral comparisons to vanishing tolerances. Such a choice is possible by the ordered error bounds. This gives precisely the sequence needed for this subsequence argument.

**Inversion.** For the shifted word, discrete inversion gives
$$
          M_{J,b}(q)=D^{-3}\sum_{h\in(\mathbb Z/L)^3}
                    C_J(h)\,e^{-i k_q\cdot h/D}.
$$
Take centered representatives. The uniform integrable tail in (4), with the factor $D^{-3}$, makes this a Riemann sum converging to the Fourier transform of $c_J$ uniformly for $k_q$ in a compact set, along each such subsequence. The same bound gives $\sup_q M_{I,1}(q)=O(1)$ on the entire finite group. By positivity the Fourier densities inherit both kernel inequalities pointwise. The ordinary transform is precisely the density specified in (5) by the spectral theorem and Fourier inversion. This proves the polynomial case. The fine spacing $1/D$ in the sum is important for avoiding aliases.

**Continuous filters.** Approximate $b$ uniformly by polynomials on $[0,2]$. Errors in the squared multiplier there are controlled cellwise by the bound for $M_{I,1}$. For any one polynomial of degree $N$, the omitted part $E_{ij}<-\log 2$ costs at most
$$
 C_b P^3\,2^{-(P-2w-2N)}
       \sum_{ij} p_i\lambda_i^{-2wD}|F_{ij}|^2 .
$$
Here the constant may depend on the approximating polynomial. This follows by changing from the column to the row weight, whose ratio to the column weight is $e^{-(P-2w)E_{ij}}$. The sum is the ordinary reversed reflected norm, bounded by a fixed separated test. On the continuum side the spectrum of $T$ lies in $[0,1]$. The ordinary densities of the polynomial filters are uniformly Cauchy because the differences of the squared multipliers are bounded by uniform errors times the base density, first almost everywhere by the spectral theorem and then everywhere by continuity. This proves (5) by taking the approximations after the two ordered limits.

## 5. Why almost every cell carries a signal

Choose a countable family of nonnegative continuous filters $b$ compactly supported inside $(e^{-v},e^{-u})$ whose positivity sets cover that interval. We claim that under (1) the sets $\{k:g_b(k)>0\}$ for countably many fixed choices of $A,b$ cover $B$ up to a Lebesgue null set.

First record the phase integration statement. For each strict point word or separated smoothed combination $A$, the ordinary chamber joint spectral measure is the phase average of the corresponding actor measures
$$
                       \mu_A=\int \mu_{\xi,A}\,d\varpi(\xi).              \tag{6}
$$
For point words, read each separated pairing $S((\Theta A)\tau_{t,x} A)$ as an average by `Resolution.receives` and `Out.ground` on that whole word translated into a slab, using `Spread.insertValue` and homogeneity. For smoothed words one can integrate this identity. On fixed compact separated supports the phase entries are bounded uniformly by the unselected spread norm, by character contractivity and `F.phase.phase.lengths.cap`. The phase readings are measurable by `Out.weak`. The same identity therefore holds for spatial Fourier transforms with every integer heat tilt. These determine the measure by Fourier uniqueness and polynomial approximation in $e^{-E}$. For measurability of the measures, one can first use compact smooth spatial momentum tests by Fourier inversion and then bounded Borel functions by a monotone class argument. The chamber and actor measures agree by the unitary identifications in §2.

Choose $m_{\rm sel}<m'<\sqrt{v^2-\beta^2}$. By [the chamber inclusion](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states) the ordinary chamber has nonzero projection on $0<E<m'$. Some word detects it by density. Equation (6) now supplies a set of phases of positive measure with a nonzero physical projection there. This step avoids assigning positive measure to the selected point itself.

For each such phase and every Borel $B'\subset B$ of positive volume its joint projection on
$$
                     \{u<E<v,\quad \mathbf p\in B'\}                     \tag{7}
$$
is nonzero. To prove this take a nonzero vector spectrally restricted to $0<E<m'$. At any of its nonzero forward momenta the invariant mass $M$ satisfies $0\le M<m'$. Its proper orthochronous Lorentz orbit has spatial momenta covering $B$ with energy $\sqrt{M^2+|k|^2}\in(u,v)$. The map from a Lorentz transformation to the spatial part of the transformed momentum is a submersion there. Indeed the three infinitesimal boosts vary the three spatial components by the positive transformed energy times arbitrary infinitesimal velocities. Thus a probability with a strictly positive smooth density on the Lorentz group gives positive probability of hitting $B'$ from each such momentum, by local submersion coordinates and a countable covering. Integrate against the vector's spectral measure and use covariance. Some transformed vector has positive mass in (7). This also works on the nonzero light cone.

Choose a single countable family of compact positive-time smeared words total in every phase. This can be done with rational points, countable dense labels at every weight in the finite-dimensional raw label spaces, and smooth unit-mass bumps shrinking to each point. Separated continuity, multilinearity and the dense point-word span suffice. The multiplier for $G$ is $\prod_a(1-e^{ik_a})^2$, nonzero off a countable union of planes. Remove those planes from $B'$. The nonzero projection just proved is detected in each of these phases by some member of this family after applying the multiplier and one of the filters. By countability, some fixed pair of choices detects it on a positive-measure set of phases. Equation (6) proves that its ordinary density has positive integral on $B'$. Applying this to a proposed uncovered positive-measure set proves the claim.


## 6. Removing thermally unlikely endpoints

Fix any $\epsilon>0$. By §5, finitely many of the densities have sum greater than some $c>0$ on an open subset of $B$ of relative volume greater than $1-\epsilon$. The lower limit of the corresponding grid fraction is at least this volume fraction, by approximating from inside with finite boxes. By (5), on retained tails the corresponding finite filtered weights in each such cell sum to at least $c/(16P^3)$, including for neutral $J$.

For one fixed word put
$$
 X_j^+=\lambda_j^{-2wD}(F^*F)_{jj},\qquad
 X_i^-=\lambda_i^{-2wD}(FF^*)_{ii}.
$$
For every fixed integer $\ell\ge2$, $\sum_j p_j(X_j^\pm)^\ell$ is bounded on retained tails by [the separated repetition estimate (5)](WILSON_ONE_SHIFT.md#3-a-signed-energy-estimate-with-no-gap-hypothesis). That argument uses independent copies and free margins, and applies without any centering. For any set of initial labels of probability $\eta$ in $\pi_J$, the total $x_{ij}$ on its columns is at most $C_\ell\eta^{1-1/\ell}$ by Hölder. On rows with labels outside $S$, restricted to $E_{ij}\le v'<v$, the total is at most
$$
          C_\ell e^{v'P}\pi_J(S^c)^{1-1/\ell}.
$$
This uses the same row weight as in §4. A common $v'<v$ exists by compact support for the finitely many filters. Choose $\ell$ large enough that $v(1-1/\ell)>v'$. Both discarded totals tend to zero under (2), also after multiplying by the bounded squared filters. Removing them can erase the positive cell bound in only $o(P^3)$ cells. Let $\epsilon$ decrease to zero. This proves the assertion in §1.

## 7. Examples of consequences and limits

**One coordinate.** Suppose, in a single spatial direction, a possibly moving circular physical momentum interval of width $W<m$ carries all the $J$ weight except $e^{-mP}$ on retained successes. Then the selected mass is at least
$$
                             \sqrt{m^2-W^2}.
$$
Indeed take $C=S$ from this interval, $v=m$, and $W<\alpha<\beta<m$. On bounded physical momentum cells the differences in that coordinate have magnitude at most $W$. A positive fraction of the annulus lies outside this strip. Apply (3) and send $\beta$ down to $W$. The other two momentum coordinates are unrestricted. In particular width tending to zero at an arbitrarily slow rate suffices for mass at least $m$ if the discarded probability has exponent $m$.

**Shift phases.** A different test allows a shift $H$ changing on every mesh, with some component between $L/4$ and $L/2$ in circular magnitude. Suppose all except $e^{-mP}$ of the $J$ weight has phase $\exp(2\pi i m_j\cdot H/L)$ in a single moving arc of length at most $c<\pi/4$ radians. All differences then have phases in the arc of radius $c$ about one. Consecutive cells along the distinguished axis have phases separated by at least $\pi/2$, so at most one of each consecutive pair can occur in $S-S$. Pair along each of the at most two intervals per line in the annulus, losing only $O(P^2)$ boundary cells. Thus (3) gives mass at least $m$ by sending $\beta$ to zero. No shrinking of the arc is needed.

This also recovers [the original one-shift implication](WILSON_ONE_SHIFT.md#1-result-and-quantifiers). Enlarge the original shift as in its equation (4). Its new deficit is at most $(P/2)^2 e^{-mP}$. Off any fixed sufficiently small arc about one, $1-\Re z$ has a strictly positive minimum on the unit circle. The thermal probability there is consequently at most $e^{-vP}$ for every fixed $v<m$ eventually. Apply the arc test and take the supremum. This proof uses the spatial differences and the phase spectra directly.

**A necessary eigenvalue count with a bounded earlier trace.** If (1) holds and $\operatorname{Tr}Q^{\theta L}\le M$ on retained successes for fixed $0<\theta<1$, there must be at least $c P^3$ distinct terminal momentum labels in $J$ carrying a transfer energy $-D\log\lambda_i\in (u,v)$ there for sufficiently large indices, for some $c>0$. Use finitely many filters as in §6 covering, say, more than half the annulus. Restrict initial states to $-D\log\lambda_j\le R/P$. There are at most $M e^{\theta R}$ such states, while the omitted probability is at most $M e^{-(1-\theta)R}$. Take $R$ fixed sufficiently large that the discarded-column bound in §6 loses less than a quarter of the annulus. Since the retained signed energies lie in a compact subinterval of $(u,v)$, the terminal energies lie in $(u,v)$ eventually. Each terminal momentum can account for at most $M e^{\theta R}$ different differences. This proves the count. The earlier trace bound is an extra input only for this last assertion.

The cell and gap tests do not assert concentration in a typical individual column. The missing dynamical estimate could be supplied by showing a positive density of absent differences after the two thermal restrictions in (2). No such estimate on the actual Wilson family is known here.

## 8. Reproduction

~~~sh
python3 -B -W error scripts/check_wilson_shift_cells.py | diff -u data/wilson_shift_cells.json -
~~~

The checks below test scalar transverse differences, slab padding and representative momentum-cell counts with exact arithmetic. They do not verify a Wilson occupation bound, continuum limits or the upstream construction.
