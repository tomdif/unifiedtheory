# From ordinary Wilson integrals to a finite test on one spectrum

[Phase transfer](WILSON_PHASE_TRANSFER.md) · [Pinned source](external/yang_mills/pins.json) · [Ordered readings](external/yang_mills/ThreeReadings/WilsonOrderedReadings.lean) · [Finite test](external/yang_mills/ThreeReadings/WilsonFive.lean)

Analytic proof for review. The finite quadrature, marked slab and repeated trace below can all be obtained from a single upstream `YM.Spec.Final C f S` record. The remaining input in this reduction is a numerical inequality on the ordinary Wilson partitions. No bound of the required strength on the refining family is established here.

## 1. A sufficient hypothesis on five ordinary boxes

Fix the record $\mathcal F$, with arbitrary upstream `YM.Gauge` $G$. At period index $p=f.\mathrm{per}(b)$ and mesh index $N=f.\mathrm{mesh}(i)$ put
$$
 P=C.S.\mathrm{period}(p),\qquad D=C.S.\mathrm{denominator}(N),\qquad
 \beta=C.\mathrm{beta}(N,p).
$$
Here and below take values of positive natural numbers when used as lengths. The spacing is $1/D$, $D$ is odd, $4\mid P$, and the measurement torus has $PD$ links around each coordinate. At this **same** $\beta$ write $Z(s)$ for the ordinary Wilson integral on the torus of tick lengths $(sD,PD,PD,PD)$ with the first entry denoting time. The upstream coordinate order puts time last. Use product probability Haar over positive links and each unordered axis pair once at each site, with density
$$
 \exp\!\left[-\beta\sum_{\square}
   \left(1-\operatorname{Re}\operatorname{Tr}U_{\square}/G.\mathrm{repDim}\right)\right].
$$
In particular $Z(P)$ is the upstream partition at $(N,p)$. For $s\ne P$ this formula defines an auxiliary rectangular integral without calling the family at a new period.

For integer $t=2k$, $2\le t\le P$, set $v=2P-t$ and
$$
 f_*=\frac{Z(P)}{\sqrt{Z(t)Z(v)}},\quad
 h_2=1-\frac{Z(t+2)}{\sqrt{Z(t)Z(t+4)}},\qquad
 \Lambda_q=(1+q^{-k})\frac{\sqrt{2h_2}}{f_*}.                     \tag{1}
$$
Thus even clocks suffice for the partition estimates. The readings themselves use physical separations $0,1,2$. For a candidate $a>0$ assume for every $e^{-a}<q<1$ and every $\eta>0$
$$
 \boxed{\quad
 \text{for arbitrarily large } b,\ \text{for arbitrarily large }i,\
 \exists\,t=2k\in[2,P]\quad \Lambda_q<\eta .
 \quad}                                                           \tag{2}
$$
The quantifiers are nested. The index $i$ can depend on $b$. A sufficient case is $t\to\infty$ and $h_2/f_*^2\le e^{-at+o(t)}$ on such witnesses. The time unit in this exponent is the original physical unit. If the clock lengths are reported in pairs of units, one must convert the exponent.

Then the unselected table satisfies `Compare C f a` and the designated field satisfies `Gapped` at $a$. Sections 2–6 prove the reduction allowing signed one-unit transfers. Section 7 gives a quadrature which also supplies the strictly positive spectrum in the existing `InitialFive` formulation. In particular there is no extra boundedness premise for a repeated marked trace along this construction.

## 2. Reflection, product tests and the common ordered limit

Use any future word $w=((x_l,v_l))_{l=1}^m$ in `C.book`. Its positions are distinct, with all times strictly positive. Write $e$ for the time basis vector, $\theta$ for reflection of time and $\tau_s$ for translation by $se$. Put
$$
 Rw=((\theta x_l,v_l^\dagger))_{l=m,\ldots,1},\qquad
 v_l^\dagger=C.\mathrm{book}.\mathrm{move}(\mathrm{Signed.mirror}\ \mathrm{timeAxis})
                  (C.\mathrm{book}.\mathrm{conjugate}(v_l)).
$$
The reversed order and signed rotation on the conjugated coefficient are both part of the definition. At a fitted mesh $N\ge C.\mathrm{ref}(d_l)$ for all token weights $d_l$, the single cylinder $O_v(y;U)=C.\mathrm{seen}(v)(y)(U)$ satisfies
$$
 O_{v^\dagger}(\theta y;U)=
 \overline{O_v(y;\mathrm{pull}(\theta,0)U)}.                        \tag{3}
$$
Use `Family.rotated` with the starred coefficient, followed by `Family.reality`, both from $\mathcal F.\mathrm{room}.\mathrm{cutoff}$. The positive temporal link at time $j$ in the pull is the inverse of the link at $-j-1$. Spatial links are carried to time $-j$. Translations use the unchanged coefficients by `Family.translation`. These are pointwise identities on arbitrary configurations.

Choose one fixed integer $W>\max_l x_l(\mathrm{timeAxis})+2$, at least 3. For the empty word take $W=3$ and products equal to one. Consider the four fixed patterns, with juxtaposition denoting concatenation,
$$
 L_n=(Rw)(\tau_n w)\quad(n=0,1,2),\qquad
 L_4^*=(Rw)w(\tau_{2W}Rw)(\tau_{2W}w).                             \tag{4}
$$
The four blocks of the last pattern are strictly inside $(-W,0),(0,W),(W,2W),(2W,3W)$ in time. Its positions are all distinct. The upstream `pairWord w n` is $R(\tau_{n/2}w)(\tau_{n/2}w)$. Translating that entire word forward by $n/2$ gives $L_n$. By $\mathcal F.\mathrm{room}.\mathrm{kernel}.\mathrm{translations}$, $S.\mathrm{expect}(L_n)=S.\mathrm{expect}(\mathrm{pairWord}(w,n))$. This translation is used **on the continuum table**. There is no $D/2$ lattice shift and no rounding argument.

Choose a real radial nonnegative smooth compact bump $\phi_j$ on $E4$, supported in the ball of radius $1/(j+1)$ about zero and of integral one. For each pattern $L$ with positions $z_l$ use the joint test
$$
 \Phi_{L,j}(y)=\prod_l\phi_j(y_l-z_l).
$$
For large $j$ the closed supports lie inside the separated configuration set. Earlier tests can be set to zero. On this tail the joint integral is one by `volume_product` in `YM/Space/Configurations.lean`, with `volume_nil` at arity zero. The support radius in the joint Euclidean metric is at most $\sqrt{|L|}/(j+1)$. Thus smoothness of $S$ implies the smeared continuum value tends to $S.\mathrm{expect}(L)$. At fixed $j$ apply $\mathcal F.\mathrm{room}.\mathrm{ordered}.\mathrm{reads}$ and `Order.neighborhood` to this one fixed test. The resulting lattice moment $M(L,j,b,i)$ tends to $S.\mathrm{expect}(L)$ along the iterated filter in the order **localization index, period index, mesh index** from outer to inner. This means mesh refinement first at fixed period and test.

By [ordered_value](external/yang_mills/ThreeReadings/WilsonOrderedReadings.lean) and the translation just proved, on that same filter
$$
 \operatorname{Re} M(L_n,j,b,i)-\mathrm{reading}(C,f,w,(j,b,i),n)\to0,
 \qquad M(L_4^*,j,b,i)\to S.\mathrm{expect}(L_4^*).                 \tag{5}
$$
The first assertion compares two different smooth tests in the limit. They need not agree at a fixed mesh, even in the absence of half-tick shifts. No arbitrary-point convergence of the primary fields is used.

## 3. One slab and one quadrature

The lattice observable of the positive word is
$$
 A(U)=\prod_{l=1}^m
   \left[D^{-4}\sum_{y\in\mathrm{Site}}
       \phi_j(C.S.\mathrm{place}(y)-x_l)\ O_{v_l}(y;U)\right].
$$
Expanding gives exactly the product test version of `Order.smears`, including coincident tuples in the sum. The power $D^{-4m}$ is part of the observable. Keep it unchanged in each copy. There is no empirical normalization and no subtraction of a mean.

First take $j$ sufficiently large to leave a fixed positive distance from both slab ends and to separate the supports in (4). Next take $P$ large enough that all translated supports, their inverse translates and their reflections are strictly inside the right-closed representative cell $(-P/2,P/2]^4$, with room to spare. Require also $P>4W+4$. Finally take $D$ large. The finite union of the `localSection` stencils of the word has a fixed maximal displacement in ticks. By `Family.localO` only links with both endpoints in the translated footprints are needed. Thus $A$ depends strictly inside the slab $[0,WD]$. Equation (3), radiality and reindexing the grid give the reflected insertion $\overline{A(\mathrm{pull}(\theta,0)U)}$ on $[-WD,0]$. An integral physical translation by $n$ is exactly $nD$ ticks. All identities hold also on the translated slabs because the supports avoid the representative seam and the stencils stay inside the slabs. This establishes the pattern identities on an eventual set of the ordered filter.

At a fixed retained $(j,b,i)$ take a finite probability $\nu$ on $G$, invariant under inversion. One may discretize probability Haar on finer finite Borel partitions of vanishing diameter, choosing a representative for each positive mass cell, then average the result with its inverse image under inversion. Compactness and continuity give weak convergence to Haar. Use **this single measure independently on every positive link** in every box, also on temporal links. Product probabilities on any fixed finite power converge to product Haar, for example by uniform approximation by sums of products of continuous functions. Cylinder continuity from `Family.continuousO`, positivity of the denominators and `Wilson.moment_formula` imply simultaneous convergence of all five raw partitions and all four normalized moments in (5). The required fineness may depend on the fixed regulator point, the word and the tolerance. Symmetry under arbitrary gauge translations of $\nu$ is unnecessary.

## 4. Exact trace and repeated moment

Merge coincident atoms and discard zero weights. Index a slice by a tuple $X$ of spatial link atoms, with product mass $\pi(X)>0$. Let $V(X)$ be the spatial Wilson energy in that slice and $K(X,Y;g)$ the sum of temporal plaquette prices from $X$ to $Y$ with temporal links $g$ indexed by spatial sites. For a positive spatial edge $e=(x,y)$ the relevant price is that of $X_e g_y Y_e^{-1}g_x^{-1}$, unchanged by inversion or cyclic permutation. Define the tick matrix
$$
 T_{XY}=\sqrt{\pi(X)\pi(Y)}
 e^{-\beta(V(X)+V(Y))/2}\,
 \mathbb E_{g\sim\nu^{\otimes\mathrm{sites}}}e^{-\beta K(X,Y;g)} .
$$
Interchanging $X,Y$ and inverting the temporal links leaves the price invariant, so $T$ is real symmetric. This argument only uses the inversion symmetry of the atomic law. Set $Q=T^D$. Summing around a ring counts each spatial weight exactly once and gives
$$
 Z_\nu(s)=\operatorname{Tr} Q^s .
$$
No transfer normalization has been suppressed.

Build a complex matrix $F$ in the same slice basis, with row the starting slice and column the ending slice. Multiply the $WD$ tick weights **before integrating out the temporal links**, inserting $A$ inside the integral and summing the interior slices. The unmarked analogue is $Q^W$. The endpoint factors are the same half weights as for $T$. Reflection of the slab exchanges endpoints, reverses the time order and inverts temporal links. Equation (3) therefore makes its reflected matrix exactly $F^*$. For the normalized atomic patterns the gluing identities are
$$
\begin{aligned}
 M_\nu(L_n)&=Z_\nu(P)^{-1}\operatorname{Tr}(F^* Q^n F Q^{P-2W-n}),\\
 M_\nu(L_4^*)&=Z_\nu(P)^{-1}\operatorname{Tr}((F^*F)^2 Q^{P-4W}).
\end{aligned}                                                       \tag{6}
$$
The second line is one normalized expectation of the fixed separated pattern (4). Its four copies have independent smearing coordinates and stay separated while $P$ grows. This avoids a coincident fourth moment.

## 5. Signed spectra, including zero

In an orthonormal eigenbasis of $Q$ write $x_i\in\mathbb R$ for all its eigenvalues and still write $F$ for the slab matrix. Keep the entire basis. For this section all clock ratios refer to $Z_\nu$. Define
$$
 p_j=\frac{|x_j|^{P/2}}{\sqrt{Z_\nu(P)}},\quad
 d_j=\frac{|x_j|^{P/2-2W}}{\sqrt{Z_\nu(P)}},\quad
 K_{ij}=d_j|F_{ij}|^2,\quad r_{ij}=x_i/x_j
$$
with ratio zero if the denominator vanishes. Then (6) becomes
$$
 C_\nu(n)=\sum_{i,j}p_j K_{ij}r_{ij}^n,\quad
 B_\nu^2=\|\operatorname{diag}(d) F^*F\|_{\rm HS}^2=M_\nu(L_4^*).    \tag{7}
$$
Here $C_\nu(n)=M_\nu(L_n)$ is real, and $B_\nu\ge0$. Indeed the direct summand is $|F_{ij}|^2 x_i^n x_j^{P-2W-n}/Z_\nu(P)$. The exponent on the source is positive, so zero sources give zero. Zero targets still contribute when $n=0$ using $0^0=1$. In the second identity use $d_j^2=x_j^{P-4W}/Z_\nu(P)$ and cyclicity. Both marginal vectors of $K$ have Euclidean norm at most $B_\nu$ by [row_fourth and col_fourth](external/yang_mills/ThreeReadings/WilsonFourth.lean). This holds for arbitrary $F$. The repeated trace is nonnegative, also in the Haar limit. Combining this with (5) shows that its ordered limit is the finite real number $S.\mathrm{expect}(L_4^*)\ge0$.

For $q\in(0,1)$ write
$$
 w_j=\frac{|x_j|^k}{\sqrt{Z_\nu(t)}},\quad
 b_j=\frac{|x_j|^{P-k}}{\sqrt{Z_\nu(v)}},\quad
 y_j=x_j^2\sqrt{Z_\nu(t)/Z_\nu(t+4)}.
$$
The vectors $w,b$ have norm one. Then $f_*p_j^2=w_jb_j$ and
$\sum_j w_j^2(1-y_j)^2=2h_2$. This proves $h_2\ge0$, including for Haar by approximation. Put $z_{ij}=[(1-r_{ij})(r_{ij}-q)]_+$. Only $q<r_{ij}<1$ can contribute, in which case
$$
 w_j\le q^{-k}w_i,\qquad
 z_{ij}^2\le 1-r_{ij}^2\le |1-y_i|+|1-y_j|.
$$
The last bound follows from $y_i=r_{ij}^2y_j$. In particular opposite signs are harmless at the initial triple. For $u>0$,
$$
 2u f_*p_j z_{ij}\le u^2 f_* b_j + w_j z_{ij}^2
 \le u^2 f_* b_j + w_j|1-y_j| + q^{-k}w_i|1-y_i|.
$$
Multiply by $K_{ij}$ and sum. Cauchy–Schwarz on both marginals gives
$$
  (C_\nu(1)-C_\nu(2))-q(C_\nu(0)-C_\nu(1))
 \le B_\nu\frac{u^2+\Lambda_{q,\nu}}{2u}
 \le u B_\nu\qquad(\Lambda_{q,\nu}\le u^2).                         \tag{8}
$$
There is no factor depending on the number of atoms or the dimension of the slice. One can equally start by passing (8) back to Haar at a fixed box, using strict slack in the price.

## 6. Quantifiers and the physical field

Fix a future word $w$, a number $q$ satisfying $e^{-a}<q<1$ and an error tolerance $\delta>0$. By (5), on an eventual set in the ordered filter the three real readings are within $\delta/2$ of the real product moments, and $|M(L_4^*)|\le |S.\mathrm{expect}(L_4^*)|+1$. Intersect this set with the fitting and geometry requirements in §3. Let
$$
 B_0=\sqrt{|S.\mathrm{expect}(L_4^*)|+2},\qquad u=\delta/B_0.
$$
Choose the successful points of (2) with $\eta=u^2/2$. They meet every eventual set just described, even after further restriction to any prescribed ordered tail. Explicitly, choose $j$ from the common localization tail. Then choose a successful $b$ after the period threshold depending on $j$, then a successful $i$ after the mesh threshold depending on $(j,b)$. This uses the frequent-event condition in the iterated filter, with no interchange of limits.

At each such point fix the integer $t$ first. By §3 take one common fine quadrature with normalized errors below $\delta/2$ for the pairs and below one for the repeated pattern, and $\Lambda_{q,\nu}<u^2$. The last request follows by continuity on positive partitions and nonnegative $h_2$. It requires no uniform absolute tolerance for the individual partition sums. Thus $B_\nu\le B_0$, and (8) with the three errors bounded by $\delta$ gives, writing $c(n)=\mathrm{reading}(C,f,w,(j,b,i),n)$,
$
 c(1)-c(2)\le q(c(0)-c(1))+(1+2(1+q))\delta
              \le q(c(0)-c(1))+5\delta .
$

The [ordered limits](external/yang_mills/ThreeReadings/WilsonLatticeSpectrum.lean) convert the frequent comparisons at every tolerance to the comparison of squared heat norms for the unselected plant. Let $q$ decrease to $e^{-a}$. Apply the same assertion to every forward translate by $n/2$ of each word, with its own fixed $W$ and $B_0$. This proves all the translated inequalities at the common rate. The symmetric-contraction argument of [WilsonInitial](external/yang_mills/ThreeReadings/WilsonInitial.lean) and [comparison_iff](external/yang_mills/ThreeReadings/WilsonLatticeSpectrum.lean) gives `Compare C f a`.

The table tested is $S$ before selection. In the Lean data below, `F` denotes the final record $\mathcal F$. For the field conclusion, [every_actor and designated_gap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean) use the same record $\mathcal F$. In the almanac $L$ of $\mathcal F$ the receiving equation is `F.phase.phase.chosen i`. At that same index the data are `L.chambers i`, `L.actors i`, `L.J i`, `(L.links i).acts`, `(L.cores i).spectral` and `EveryPhase.boundary_zero_energy L i`. At `F.α.atPoint` the identification is `L.baseR`. Thus the implication excludes the energy band $(0,a)$ and nonzero momentum support of invariant mass squared below $a^2$, and identifies the zero-energy space with the vacuum line. A nonzero excitation requires additional evidence.

## 7. Optional strict positivity on the finite quadrature

There is a choice giving the strictly positive finite list used by [Five](external/yang_mills/ThreeReadings/WilsonFive.lean) without discarding any eigenvector. First $\beta>0$ follows already from the record. In `YM/RG/History.lean`, `C.path.levels.fits.delayed N` gives $1<\widehat\beta_N$. The lower bound in `(F.room.cutoff.wilson.represents N p N le_rfl).band` gives $\widehat\beta_N/2\le\beta$. This works for any record here without simplicity of the group.

Take atomic probabilities $\mu_l$ tending weakly to Haar, and $0<\epsilon_l<1$ tending to zero. On **every** link take
$$
 \nu_l=(1-\epsilon_l)\operatorname{Law}(A^{-1}B)+\epsilon_l\delta_1,
 \qquad A,B\text{ independent with law }\mu_l .
$$
This is inversion symmetric by exchange and tends to Haar. It is also usable on all boxes and all inserted patterns of §3.

Write $g\cdot Y$ for the site action with $(g\cdot Y)_{xy}=g_x Y_{xy}g_y^{-1}$. The unaveraged temporal factor equals $H(X,g\cdot Y)$, where
$$
 H(X,Y)=\exp\!\left[-\frac{\beta}{2G.\mathrm{repDim}}
                  \sum_e\|X_e-Y_e\|_{\rm Frob}^2\right].
$$
This is the unitary trace-price identity. The same site action on both arguments is an isometry of this distance. The Gaussian is strictly positive definite on every finite list of distinct real coordinate tuples. For a direct proof factor out its positive one-argument diagonal factors and expand $\exp(c\langle X,Y\rangle)$ with $c>0$ in tensor powers. A null combination vanishes against every monomial, hence against every polynomial. Polynomials separate a finite list pointwise by interpolation. This also covers a one-element group.

Condition on the Bernoulli subset of temporal sites taking the difference part of $\nu_l$. Draw independent identically distributed site tuples $a,b$ with independent $\mu_l$ entries there and identity elsewhere. Then $g=a^{-1}b$ and
$$
 \mathbb E H(X,g\cdot Y)=\mathbb E H(a\cdot X,b\cdot Y).
$$
For this subset the matrix is positive semidefinite by taking a Gram representation of $H$ on the finite union of possible rotated tuples and averaging each feature vector independently. The empty subset has strictly positive probability $\epsilon_l^{\#\mathrm{sites}}$ and contributes the strictly positive definite matrix $H(X,Y)$ on the slice states. The boundary masses and spatial weights are a congruence by an invertible positive diagonal. Thus $T$, and also $Q=T^D$, are strictly positive definite. No exact gauge invariance of the finite prior is asserted.

For this choice put $h_1=1-Z_\nu(t+1)/\sqrt{Z_\nu(t)Z_\nu(t+2)}$. Then $h_1\le h_2$. In fact the second difference of $\log Z_\nu$ with step two is the sum of three consecutive unit-step second differences with weights $1,2,1$, each nonnegative by log convexity. Therefore the price in [InitialFive](external/yang_mills/ThreeReadings/WilsonInitial.lean) follows directly from the even-clock price. Here the auxiliary $t+1$ is only computed on the finite list. In (7), $d_j=p_j/x_j^{2W}$ exactly. Thus (7) gives the required `measured` and `fourth` entries in that positive-spectrum formulation. Taking the witnesses of §6 with this quadrature proves `InitialFive C f a` under (2). The same conclusion also follows if (2) is stated directly with the Haar value of $h_1$ in place of $h_2$. In that case include $t+1$ instead of $t+4$ among the five quadrature clocks and use the positive-list price directly. This is an analytic instantiation of the finite test, without a Lean formalization of the quadrature or ordered product tests.

## Source audit

Paths are relative to the [pinned October submission](external/yang_mills/pins.json) under `submissions/openai-20261028/submission/YM`.

| Source | Input used |
| --- | --- |
| `Spec/Closed.lean` | `Seed.cutoff`, `Seed.ordered`, `Seed.kernel`, `Final.room`, `Final.phase` |
| `Lattice/Scale.lean`, `Extraction/Orders.lean` | Odd denominator, period divisible by four, representative cell, strict retained sequences and iterated tails |
| `Gauge/MatrixGroup.lean`, `Wilson/Law.lean` | Compact faithful unitary image, price, positive-link prior, face energy and normalized moment |
| `Euclid/Register.lean`, `Euclid/Words.lean`, `OS/Schwinger.lean` | `reflectedToken`, `reflectedPoint`, `Positive`, `travel` |
| `Source/Construction.lean`, `Source/Local.lean`, `Lattice/Path.lean` | `reality`, `rotated`, `translation`, `continuousO`, `localO`, `footprint`, `LocalOn`, `pull` |
| `Extraction/LatticeFamily.lean`, `Extraction/Limits.lean` | `book`, `seen`, `num`, `Order.smears`, `Order.Ordered.reads` |
| `Euclid/Table.lean`, `Space/Configurations.lean` | Translation of separated table readings, smoothness, product volume |
