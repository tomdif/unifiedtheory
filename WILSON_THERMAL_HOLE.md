# A spectral test on the original Wilson four-cubes, directly for the unbounded fields

26 December 2026 (New York) · Conditional proof for review · [Selection and the Wightman boundary](WILSON_SELECTED_HOLE.md) · [Replicated sources](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/thermal.md#3-the-ordered-limits)

## 1. Which entries of the spectrum to test

Use the Wilson four-cubes and **the same** extraction and primary fields as the continuum data of the first link. In its pinned source, YM/Lattice/Scale.lean gives the physical period $P$ divisible by four, $D=D_N$ ticks per unit and $S=PD$ ticks around the circle. Use the Wilson transfer $Q$ divided by its Perron root, positive semidefinite with the ordinary gauge projection, self-adjoint and trace class at positive integer powers used here. Choose simultaneous eigenvectors for time transfer, spatial translations and electric center flips. On its positive list put
$$
   Q v_j=\lambda_j v_j,\qquad E_j=-D\log\lambda_j,\qquad
         p_j=\lambda_j^S/z,\qquad z=\operatorname{Tr}Q^S .
$$
Write $c_j$ for the electric center character and $k_j$ for spatial momentum in the convention that translating a slab operator by $x$ conjugates it by $U(x)$ with eigenvalues $e^{i k_j\cdot x}$. Reduce $\Delta k_{ij}=k_i-k_j$ modulo $2\pi D$ per axis to the centered Brillouin zone. Write $\Delta E_{ij}=E_i-E_j$.

For an open set $\mathcal O\subset(0,\infty)\times\mathbb R^3$ and compact $K\subset\mathcal O$ form the following number, using **only** the transfer list with these labels:
$$
 r(K)=\sum_j p_j\,\mathbf1\{\exists i:\ c_i=c_j,\
                       (\Delta E_{ij},\Delta k_{ij})\in K\}.          \tag{1}
$$
The condition is that $r(K)$ tends to zero in the ordered limits for each such $K$. In fact a subsequential test for a single smaller rectangle at a time will suffice below. No field matrix entries have to be estimated in (1).

**Conclusion.** The selected Wightman translation spectrum misses $\mathcal O$. If $\mathcal O$ intersects every nonzero forward orbit of mass less than $b$, the selected theory has gap at least $b$. For example one may test just
$$
 a<E<b,\qquad 0<k_1<b,\qquad |k_2|,|k_3|<\epsilon                 \tag{2}
$$
with any $0\le a<b$ and any fixed $\epsilon>0$. For mass $\mu<b$ take $\max(a,\mu)<E<b$ and $k_1=\sqrt{E^2-\mu^2}$, $k_2=k_3=0$. The case $\mu=0$ is included. Dropping the momentum and character restrictions yields a stronger sufficient hypothesis needing only energies.

We use the ordinary Wilson cutting formula, the separated copies from Seed.copies, the generic point limits and the continuum data in the first link. We do **not** use a rate for the absolute initial energy, a fixed-order expansion of a blocked measure, an approximation by uniformly bounded test functions, or the separate pressure hypotheses of the counting arguments. In particular a large multiplicity at tiny energies does not directly violate (1). This is a sufficient condition. Nothing below proves (1) at the required couplings.

## 2. A uniform column estimate from time repetitions

Take a point word $A$ with distinct strictly positive times, inside a fixed slab of physical width $w_0\in\mathbb N$, with positive margins at both ends. Approximate placements by fine sites, keeping the same fixed labels. Let $A_D$ be its slab operator in $w=w_0 D$ ticks, normalized as $Q^w$. Write kernels with the earlier wall as the row and the later wall as the column, so multiplication reads the slabs in chronological order. There are free ticks of padding on both ends. This is a bounded operator **at each cutoff**. The pin's YM/Source/Construction.lean gives locality on the fixed stencil, gauge invariance, translation, reality and signed orthogonal covariance. These implement the adjoint by reflected conjugation, with the label law of YM/Euclid/Words.lean. Local gauge invariance also gives conservation of $c_j$. Indeed choose the center seam in each spatial direction away from this bounded support. Changing the seam on either wall differs by a gauge transformation and acts identically on physical vectors.

Put $B=A_D^* A_D$ and
$$
            L_j=\lambda_j^{-2w} B_{jj}.
$$
For any integer $l\ge1$ with $l(2w+D)\le S$, put $R=S-l(2w+D)$. Then
$$
 \boxed{\displaystyle
 \sum_j p_j L_j^l\le
       z^{-1}\operatorname{Tr}\{Q^R (Q^{D/2}B Q^{D/2})^l\}
                  \le C_A^l.}                                      \tag{3}
$$
A fractional half-power in this display is solely spectral notation. In the cyclic word all free gaps are integer ticks. For the first inequality apply scalar Jensen to the spectral distribution of the positive operator $Q^{D/2}B Q^{D/2}$ in each $v_j$, then multiply by $\lambda_j^R/z$ and sum. Positive lists suffice also for $R=0$, since the sandwiches annihilate the kernel of $Q$. The trace on the right repeats the reflected pair $l$ times with a free physical unit between successive pairs, adding the whole remainder at the closing gap. This argument needs no division of the circumference into exactly equal parts.

For the second inequality $C_A$ is independent even of $l$, eventually in the ordered limits. We give the geometry because using a cell bound for an arbitrary number of independently positioned marks would not give that assertion. Use the cell argument in the second link, YM/Cells/Packing.lean (CellHyp.centered), the Wilson chessboard inequality and the integer slide bound in YM/Cells/Slide.lean. Take a fixed level $m$ with cell side $1/D_m$ small compared to the time separations, the margins and one. The copies of $A$ and its reverse occur at **integer physical translations** of just two patterns. Those translations are multiples of the cell side. Thus the number of distinct offsets to avoid modulo a cell side in each coordinate is bounded by twice the number of letters in $A$, independently of $l,P,D$. Choose a shifted tiling leaving all centers a fixed fraction of a cell away from the walls, possible by excluding intervals of total length less than half the side. Fixed stencils fit eventually. Different occurrences are in distinct cells by time separation, including at the closing gap.

Fold into the base cell, using the finitely many signed coordinate changes and conjugations. For each folded single letter use a fixed finer level $m'$ with cells smaller than one tenth of the wall margin and satisfying the centered bounds for all the transformed labels. The smaller odd-width cells tile the larger ones. In each coordinate bracket the letter between adjacent small-cell centers. The root of the repeated larger-cell array is log convex on integer displacements inside this bracket. Translating the array by one tick moves the folded letter by opposite displacements in the two equally numerous orientations, so chessboard gives the geometric-mean inequality. Take the maximum at the endpoints successively in every coordinate. At those centers apply the finer chessboard estimate, with unit tests on all unused cells. The number of occupied fine cells equals the number of large cells, hence the large-cell root is bounded by the centered bound for a single letter. Applying this to every occupied large cell proves (3). The constants can be taken uniform on bounded sets of fixed labels and placements with a fixed positive lower time separation and margins. The same reasoning bounds each two-word expectation at any fixed nonnegative integer physical delay, independently of that delay once the circle is sufficiently long.

In particular the mass contributed by any set $J$ of initial columns obeys
$$
             \sum_{j\in J} p_j L_j\le
             C_A\left(\sum_{j\in J}p_j\right)^{1-1/l}.              \tag{4}
$$
For a vanishing probability $l=2$ suffices. One may use $l=\lfloor P/(2w_0+1)\rfloor$ to keep an exponential rate in $P$ with only a constant loss at any fixed exponent. No pointwise bound on the individual fields uniform in the cutoff is involved.

## 3. Direct convergence of a joint spectral test

Use the positive finite measure
$$
       \nu_D=\sum_{i,j}p_j\lambda_j^{-2w}|(A_D)_{ij}|^2
                    \delta_{(\Delta E_{ij},\Delta k_{ij})}.          \tag{5}
$$
The subscript suppresses $P$. Negative energies are allowed. The mass is bounded by (3). For integer $n\ge0$ and spatial mesh displacement $x$,
$$
  \int e^{-nE+i k\cdot x}\,d\nu_D
   =\frac{\operatorname{Tr}
       (Q^{S-2w-nD} A_D^* Q^{nD}\,U(x) A_D U(x)^{-1})}{z}.          \tag{6}
$$
There is padding also when $n=0$, so the kernel of $Q$ contributes nothing. For $x=0$ the left side is nonnegative and bounded by a constant independent of fixed $n$ in the ordered upper limit by §2. These are precisely the lattice pairings of the reflected word and its simultaneous time and space translate.

Take first an $A$ having all projections distinct **within the word** on each axis. For $f\in C_c^\infty(\mathbb R^3)$ let $g$ be Schwartz with $\int g(x)e^{ik\cdot x}\,dx=f(k)$. Multiply (6) by $D^{-3}g(x)$ and sum over the full covering spatial mesh. By Poisson summation the multiplier on the centered zone is $\sum_{m\in\mathbb Z^3} f(k+2\pi Dm)=f(k)$ for large $D$. Thus
$$
 \lim_{\rm ordered}\int e^{-nE} f(k)\,d\nu_D
     =\int g(x)\, S((\Theta A)\,\tau_{(x,n)}A)\,dx
     =\int e^{-nE} f(k)\,d\nu_A^{\rm OS}.                          \tag{7}
$$
The last measure uses the joint spectral theorem for OS time and spatial translations. The latter are strongly continuous unitaries by the separated Gram kernel, commute with time translations on the word span, and hence commute with the time spectral projections.

Here are details for the first limit. After truncating the Schwartz tail, on each sufficiently large torus remove small neighborhoods of the finitely many hyperplanes where a projected coordinate of one half equals one of the other. Times are automatically distinct. The lost integrals and sums are small by (6) at $x=0$, Cauchy–Schwarz, and the vanishing volume of the neighborhoods. Use smooth cutoffs if desired. On the remaining compact set the combined positions are cyclically generic for all sufficiently large periods, with room for rounding. YM/Extraction/Limits.lean, Meshes.onK and VolumePoints, give convergence of the mesh sums there by uniform convergence and then ordinary Riemann integration at the fixed period, followed by uniform volume convergence. The continuum tail is bounded by the OS norm squared times the $L^1$ tail. This proves (7) in the sense of ordered upper and lower errors. It requires no point-limit statement on an exactly reflected diagonal.

Consequently on continuous compact spectral tests in $(E,k)$ the ordered limits of (5) agree with the OS measure. For completeness use $x'=e^{-E}$. For nonnegative smooth $f$ each fixed nonnegative integer moment of the resulting positive measure weighted by $f$ converges by (7). In the limit all the moments are bounded by a common constant, because the OS support has $0\le x'\le1$. The first moment controls tightness at infinity, and the next moment gives uniform integrability for each fixed moment along a diagonal sequence. Every weak limit therefore lives on $[0,1]$ and equals the weighted OS measure by polynomial approximation. This argument also works by choosing a violating sequence that achieves the ordered bounds for the first successively many moments. A compactly supported continuous function of $E$ extends by zero at $x'=0$. Linearity and uniform approximation by finite sums of product tests give the claimed convergence. One may allow an atom at $x'=0$ in the compactness argument. It cannot affect the conclusion on compact energy tests.

## 4. From rare columns to the chosen Wightman theory

By (4) and center conservation, $\nu_D(K)\le C_A r(K)^{1-1/l}$. In particular (1) excludes the unselected joint OS measure on the open set. It suffices that for each positive smooth product test on a compact rectangle there exist arbitrarily large periods and arbitrarily fine meshes there making $r$ for that rectangle arbitrarily small, in the precise sense $\liminf_P\liminf_D r=0$ along the given extraction. Indeed the test converges to a unique value in the ordered error sense, and one can take the indicated lower limits. Different rectangles need not use the same subsequence. Approximating a word with time separations by ones with distinct coordinate projections preserves the exclusion, by continuity in the OS norm of separated point vectors. This follows by expanding the squared norm of their difference in the reflected Gram kernel.

For clarity the following are the modifications to [the selected-interval proof](WILSON_SELECTED_HOLE.md) when the missing set includes a spatial frequency constraint.

1. Work on a positive product test $\phi(E) f(k)$ supported in an open rectangle in $\mathcal O$, with smooth compact factors. First replace $\phi$ by a polynomial in $e^{-E}$, then use the spatial Fourier integral of $f$ as in (7). The integrals at each character are continuous in the character, since each shifted pairing is continuous there and bounded by the unshifted OS norm squared, itself continuous and bounded on the character space. Hence phase averaging gives the unselected answer for the product test. Positivity and full support imply zero for every phase, and varying the tests kills the corresponding joint projection on all words, including mixed pairings.
2. In the selected tube, increase a single time gap by $s$ and translate the points to its right spatially by $y$. On the imaginary section the continuation in the increment gives the OS pairing with $e^{isH_{\rm OS}}U(y)$ for real $s$, exactly as in §4 of that proof. The bound by the two norms is uniform in both shifts. Integrate against Schwartz functions of $s,y$ with positive-sign transforms $\phi,f$, as well as a compact smooth spatial test of the original positions. The result is zero.
3. This amounts to multiplying by $\phi(e_j)$ in the damped formula there and convolving in the spatial shift of the right block. To justify using that formula under a noncompact spatial translation integral, first truncate both shift integrals smoothly. For real shifts and fixed imaginary heights the OS bound permits removal of the truncation on the imaginary section. On the distribution side every translated compact spatial test has Schwartz seminorms of at most polynomial growth in $y$, and the time factor costs at most polynomial growth in $s$ at fixed positive gap heights. Thus the operations converge there too. The holomorphic identity in the other times, followed by the joint boundary, now says that the real-time and spatially filtered distribution vanishes. The real shifts give precisely the Wightman translation pairing on product smearings, so $\phi(H) f(\mathbf P)=0$ on the dense cyclic span and everywhere. Using a countable cover by rectangles gives the conclusion.

This proves §1. In particular the difficulty in this approach is a specific statement about the refining **finite-clock transition list**. It is unnecessary to identify each vector in that list with a limiting particle. A positive transition count alone is also not a refutation of a gap, since the counted entries could be invisible to local fields.


## 5. Verification of finite steps

The [finite checks](scripts/wilson_hole_checks.py) use exact fractions in twelve examples, including degeneracies, unequal closing gaps, two characters and order-four translations. They check (3), the masked power version of (4), the momentum windows, (6), and scalar filtering and boost identities. [Recorded counts](data/wilson_hole_checks.json) replay with no write flag. The [fourteen Lean lemmas](UnifiedTheory/Audit/WilsonHoleChecks.lean) include the tangent inequality, Jensen with arbitrary nonnegative weights, the corresponding weighted diagonal bound, the finite support and difference tests and boost algebra. [Axiom list](scripts/CheckWilsonHoleChecks.lean). These checks concern the indicated finite steps only.
