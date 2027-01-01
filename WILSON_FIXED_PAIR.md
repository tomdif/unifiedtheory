# Two fixed Wilson cubes and the physical spectrum

Updated 1 January 2027, New York · [Lean modules](external/yang_mills/ThreeReadings/) · [Replay](scripts/check_wilson_phase_transfer.py) · [Results](data/wilson_phase_transfer_lean_432.txt)

**The mass gap remains open.** Lean checks the implication [atomic_gap](external/yang_mills/ThreeReadings/WilsonAtomicGlue.lean) for a given upstream `YM.Spec.Final C f S`. The [common slab proof](WILSON_MARKED_CUT.md) now discharges its `Glue` hypothesis from the cutoff law. The remaining input `Starts` is a numerical inequality for ordinary Haar partitions. I have no proof of this inequality on a refining four-dimensional family. This replay does not build the upstream existence theorem for all simple groups.

**1 January update.** [The rectangle argument](WILSON_RECT_PRESSURE.md) derives the free traces, cube normalizations and finite spectral formulas in Lean. The [automatic construction](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) supplies both `Cut` and `Glue`. The rectangle loss is bounded above by the two-cube difference. The same numerical threshold on this smaller loss gives the full conditional mass bound.

## 1. The physical test

Let $D$ be the mesh denominator, $P$ the retained physical period and $\beta$ the coefficient of **that measurement**. Write $Z(s)$ for the upstream Wilson partition on the four-cube with $sD$ ticks per side, with probability Haar on each link. For a fixed positive integer $R$ set

$$
\Delta_R=16\log Z(2R)-\log Z(4R).
$$

The two calls to [Wilson.partition](external/yang_mills/ThreeReadings/WilsonBoxGap.lean) use the same coefficient as each other and as the reading on the $P$ cube. In particular no selection at a new period is required. For arbitrarily late retained periods, require arbitrarily late retained meshes there with $\Delta_R<H$. The inequality is strict. No uniform margin below $H$ is needed. Choose one row and one $R$ for the entire theory.

| Row | $H$ | $q_0$ | Resulting mass lower bound |
|---|---:|---:|---:|
| wide | $16/700$ | 0.997 | $-\log(0.997)/(2R)$ |
| middle | $16/800$ | 0.835 | $-\log(0.835)/(2R)$ |
| fast | $16/1500$ | 0.39 | $-\log(0.39)/(2R)$ |

The constants come from the [earlier rectangle argument](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean). The present proof reaches the exact retained period, allows signed finite spectra, and applies to the upstream Wightman system. Other analytic criteria, including the [larger threshold from momentum sectors](WILSON_COUPLED_CORNERS.md), are separate.

Let $a=-\log q_0/(2R)$. Under the two hypotheses the original actor has a unique vacuum up to scalar, no energy in $(0,a)$, and no nonzero momentum with invariant square below $a^2$. The bound holds for [every character](external/yang_mills/ThreeReadings/WilsonBoxGap.lean) of the same decomposition. For a simple gauge group the original actor also has a nonzero spectral support point at or above the floor.

## 2. Results that do not require the pressure bound

[WilsonNontrivial](external/yang_mills/ThreeReadings/WilsonNontrivial.lean) proves that **every given Final for a simple gauge group** has a positive-energy support point. No initial heat-loss witness or additional trace normalization is needed. The comparator has two independent weight-four labels, one with one-point value $1$, the other with one-point value zero and nonzero mixed two-point value. The rank comparison implies that the physical label space is too large to consist only of the unit. Center a nonzero label in the chosen phase. Its field acts nontrivially by faithfulness and has zero vacuum expectation. On a one-dimensional space this is impossible. The zero-energy projection and the forward cone give positive-energy support. This argument does not infer that a particular field creates a nonzero vector on the vacuum solely from faithfulness.

For a future word $w$ let $C_{w,u}(n)$ be the real part of the actual smeared lattice reading of the translated reflected pair, and $D_{w,u}(n)=C_{w,u}(n)-C_{w,u}(n+1)$. The [ordered limit](WILSON_PHASE_TRANSFER.md) takes mesh first, period second and test width last. If a nonzero spectral support point has invariant square below $a^2$ with $a>0$, then [signal_of_mass](external/yang_mills/ThreeReadings/WilsonBoxSignal.lean) gives **one word** $w$ and **one number** $d>0$ with

$$
 D_{w,u}(n+1)-e^{-a}D_{w,u}(n)>d e^{-an}
$$

eventually in the ordered filter for each integer $n\ge0$. The threshold in the filter may depend on $n$. This conclusion needs neither finite gluing nor a pressure estimate. A failed comparison produces a strict increase in $e^{an}D_w(n)$ at one time in the limit. Translate that word to start at the failed comparison. Convexity of the rescaled losses bounds every subsequent increase from below. The result passes back to the finite readings, allowing half the strict margin. For a simple group at least one finite rate fails in this way.

With the finite gluing in hand, [invariant_floor](external/yang_mills/ThreeReadings/WilsonBoxFloor.lean) also gives a quantitative restriction on the actual Haar partitions. If $M$ is the invariant mass of any nonzero support point, then for **each fixed** $R$ and row, eventually in retained periods and then eventually in their meshes,

$$
 \Delta_R\ \ge\ H e^{-2RM}.
$$

Indeed [scaling](external/yang_mills/ThreeReadings/WilsonBoxRescale.lean) both $H$ and $q_0$ by $e^{-2RM}$ preserves the certificate and raises the resulting lower mass bound by $M$. A cofinal strict violation would therefore exclude the given point. In particular a proof that $\Delta_R\to0$ at a *fixed* physical size under mesh refinement would conflict with nontriviality under this identification. A gapless phase forces the unscaled lower bound for every fixed size. Conversely the presence of a positive-energy point alone does not exclude a sequence of excitations approaching zero.

## 3. What Lean proves about finite approximations

[WilsonQuadrature](external/yang_mills/ThreeReadings/WilsonQuadrature.lean) constructs measurable finite-range maps $r_k$ on the compact matrix group converging pointwise to the identity. For two independent probability Haar elements $A,B$ use the single-link law

$$
 \nu_k=\operatorname{Law}\big(r_k(A)^{-1} r_k(B)\big).
$$

Swapping $A,B$ gives exact inversion symmetry. The limiting quotient has probability Haar law. On each finite edge set, couple independently using one such pair per edge. Dominated convergence gives convergence of the integral of every continuous function. This proof needs no quantitative covering bound, choice of inverse-compatible representatives or gauge invariance of the atomic law.

[WilsonBoxApprox](external/yang_mills/ThreeReadings/WilsonBoxApprox.lean) applies this construction to the actual partition functions, their logarithms, normalized moments and smeared sums. It proves convergence as $k\to\infty$ at each fixed regulator. [WilsonBoxWindows](external/yang_mills/ThreeReadings/WilsonBoxWindows.lean) allows separate compact smooth factors for the individual insertions. The integrals of the test and of its absolute value must eventually be one, with support eventually in each neighborhood of the separated center. Continuity of the separated kernel and the ordered limits suffice. Translating all positions of a pair together preserves the continuum value.

[WilsonAtomicGlue](external/yang_mills/ThreeReadings/WilsonAtomicGlue.lean) then deduces the simultaneous approximation property from the finite identities in §4. In particular, the four-copy pattern has a finite ordered limit. Its square root supplies the needed norm bound. The atomic accuracy can be increased after the available pressure margin is known, independently at each regulator. No uniform convergence in the number of links, movement of a clock through a fixed-regulator limit, or bound on coincident fourth powers is assumed.

## 4. Construction for the finite identities

The free transfer construction and the spectral expansions below now have [Lean proofs](WILSON_RECT_PRESSURE.md#proof-of-pressure-propagation). [The common slab proof](WILSON_MARKED_CUT.md) verifies the localized windows and identifies all marked sums with copies of one open slab. See [the quadrature review](WILSON_BOX_QUADRATURE.md) for details on the reflection signs and the orientation of the two matrices. Here use precisely the laws $\nu_k$ of §3. They have the finite support, symmetry and product convergence used in that argument.

Choose an integer $W$ greater by at least two than the largest time of a letter in $w$, with $W\ge3$. For the empty word any $W\ge3$ works. Write $\theta w$ for the reversed word with time reflection, conjugation and signed rotation on the labels. Write $\tau_s$ for time translation by $s$. Take the patterns

$$
  (\theta w)(\tau_n w)\quad(n=0,1,2),\qquad
  (\theta w)w(\tau_{2W}\theta w)(\tau_{2W}w).
$$

The first three are the original paired words shifted in their entirety by $n/2$. This shift is made in the choice of continuum centers. The only relative translations on the lattice are by whole units, or $nD$ ticks. The fourth pattern has its four blocks strictly in $(-W,0),(0,W),(W,2W),(2W,3W)$. At every center use the same normalized, real, nonnegative radial four-dimensional bump of radius $1/(j+1)$ and take the product over the letters. The measure identity is the upstream `Points.volume_product` in `YM/Space/Configurations.lean`. Use zero tests for early radii that could meet a collision. Empty products are one. This supplies the windows, including a pair window for any other fixed $n$ by the same rule.

For sufficiently large $j$ these supports leave collars at the joins. For sufficiently large $P$ they and their reindexings avoid the representative seam, with $P>4W+4$. At the next stage choose $D$ large enough to fit the finitely many fixed stencils and references. The upstream `Family.localO`, translation, reality and signed rotation formulas put the whole marked insertion inside its slab and give the conjugate reflected insertion. All these assertions are pointwise on link assignments. They survive replacement of Haar by $\nu_k$.

At fixed $k$ use the [finite alphabet of positive singleton masses](external/yang_mills/ThreeReadings/WilsonAtomicSum.lean). For each spatial geometry of sides $(2x,2y,2z)$ in physical units, index the cut by tuples of spatial link atoms $X$. Let $\pi(X)$ be their product weight and $V(X)$ the energy of spatial faces in that slice. With temporal edges $g$ and temporal-face energy $K$, the tick matrix is

$$
 T_{XY}=\sqrt{\pi(X)\pi(Y)}e^{-\beta(V(X)+V(Y))/2}
      \sum_g \pi_{\rm time}(g)e^{-\beta K(X,Y;g)} .
$$

Inversion of $g$ reverses the time strip. The price is invariant under inversion and cyclic permutation of the plaquette product. Thus $T$ is symmetric, with strictly positive entries. Trace gluing counts the edges and faces exactly once. Put $Q=T^D$, let $\rho>0$ be its Perron root and $x_i$ its eigenvalues divided by $\rho$, with $x_0=1$. The real symmetric spectral theorem and Perron bound give $|x_i|\le1$. The [Lean proof](external/yang_mills/ThreeReadings/WilsonDiagonal.lean) also works with any signed eigenvalue of maximal modulus as the common divisor. In this convention the scalar logarithm below uses $\log|\rho|$, and even powers cancel the sign. The unnormalized log partition at time $2t$ is

$$
 2t\log\rho+\log\sum_i (x_i^2)^t.
$$

The same atomic law, plaquette price and $\beta$ are used on every auxiliary geometry. Coordinate permutations leave the product sum unchanged. These facts supply `Cell` and `Boxes`, including the two required rotation equations. A zero argument, unused in those equations, can be filled by a one-state cell.

In the measurement geometry put $p=P/2$. This is an integer since $4\mid P$. Form the matrix $F$ by summing a strip of $WD$ ticks with the positive smeared word inserted before summation, using the same endpoint half weights, and divide by $\rho^W$. Express it in the eigenbasis of $Q$. The reflected matrix is $F^*$. Write $X=\operatorname{diag}(x_i)$, $z=\sum_i x_i^P$. The two trace formulas are

$$
 C(n)=z^{-1}\operatorname{Tr}(F^*X^n F X^{P-2W-n}),\qquad
 B^2=z^{-1}\operatorname{Tr}((F^*F)^2 X^{P-4W}).
$$

Expanding the product test in the marked strip gives exactly the lattice weights $D^{-4}$ per letter, including the repeated copies. Expanding each trace in the diagonal basis gives `read` and `repeatNorm`. For $x_j=0$ the source exponents are strictly positive and the source column contributes zero, matching Lean's total division. A zero target at $n=0$ is retained. The squared norm is nonnegative because $P-4W$ is even. These are the three scalar identities of `Glue`. They concern finite sums at every $k$. No lower bound on a transfer eigenvalue away from the Perron root enters.

## 5. From two cubes to the exact period

Measure lengths in blocks of two physical units. Let $L(x,y,z,t)$ denote the log partition, and $H_A(n)=2L(A,n)-L(A,2n)$ the log inverse purity in spatial geometry $A$. Normalized log pressure decreases in each side because the positive even power sum with its leading term removed decreases in the clock. Write $h(n)=H_{(2n,2n,2n)}(n)$. Three spatial doublings give $h(R)\le\Delta_R$.

[WilsonBoxStep](external/yang_mills/ThreeReadings/WilsonBoxStep.lean) lets one spatial side grow from $2n$ to **any** integer $p\in[2n,4n]$. Put $A=(2n,y,z)$ and $A'=(p,y,z)$. Use the upper pressure comparison from $2n$ to $p$ at clock $n$, then the lower comparison from $4n$ down to $p$ at clock $2n$. Interchange the old side and clock in the latter. This gives

$$
 H_{A'}(n)\le\frac{p}{4n}\{2H_A(n)+H_A(2n)\}
 \le 2H_A(n)+H_A(2n).
$$

[WilsonBoxScale](external/yang_mills/ThreeReadings/WilsonBoxScale.lean) uses $z(2n)-1\le(z(n)-1)^2$ and a rational lower bound on the logarithm to turn small $H_A(n)$ into a quadratic bound on $H_A(2n)$. The four scalar caps in each row are checked with exact rational arithmetic. Three side changes and one clock change at the full doubling give $h(2n)\le Hq_0 s^2$ if $h(n)\le Hs$ and $0\le s\le1$. Thus $h(R2^j)\le H q_0^{2^j-1}$.

Take $n=R2^j$ with $2n\le p\le4n$. Three final partial enlargements reach $(p,p,p)$ and give

$$
 \sum_{i\ne0} |x_i|^{2n}\le q_0^{2^j},\quad
 |x_i|\le e^{-a}\ (i\ne0),\quad
 \left(\sum_{i\ne0}|x_i|^{2p}/z(p)\right)^{1/2}\le q_0^{2^j}.
$$

Here $z(p)$ uses the two-unit clock convention in this section. No divisibility of $p$ by $R$ or by large powers of two is required.

For $q=e^{-a}$ and signed $r=x_i/x_j$, the defect at time zero has factor $(1-r)(r-q)$. It is nonpositive on the Perron source column and at most one everywhere else. [WilsonBoxMark](external/yang_mills/ThreeReadings/WilsonBoxMark.lean) uses Cauchy–Schwarz and the four-copy bound on the other columns. [WilsonBoxPass](external/yang_mills/ThreeReadings/WilsonBoxPass.lean) gives

$$
 D(1)-qD(0)\le q_0^{2^j}B+4\epsilon
$$

when the three individual readings have error at most $\epsilon$. For a given tolerance the proof first fixes the norm bound and then chooses the period large enough that the right side is at most $5\epsilon$. The [ordered comparison](external/yang_mills/ThreeReadings/WilsonBoxGap.lean) applies this to every forward translate. The earlier [character and spectral transfer](WILSON_PHASE_TRANSFER.md) then applies.

## 6. Remaining work

The [localized marked slab identities](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) in §4 have been proved in Lean. The main analytic problem is to bound the [rectangle loss](WILSON_RECT_PRESSURE.md) or the two-cube difference at some fixed physical scale, using one coupling. The [audit of the upstream scalar terms](WILSON_BOX_UV_AUDIT.md) explains why comparison of the field-dependent couplings alone does not do this. In particular, the zero-leg vacuum term and the final coarse partition both enter $\Delta_R$. Estimating two separately retuned actions does not establish the stated inequality. Neither the [logarithmic-clock proposal](WILSON_CLOCK_INTERIOR_2.md) nor the [multi-size bound](WILSON_CLOCK_RECTANGLE_REVIEW.md) supplies the missing numerical estimate.

See [the replay instructions](WILSON_PHASE_TRANSFER.md#reproduction) for Lean 4.32.0 and the pinned checkout. This is a verification of implications and nontriviality within the stated interface. The field-theoretic acceptance of that interface and the construction of a record for each group are separate issues.
