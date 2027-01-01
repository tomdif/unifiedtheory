# Shifted momentum sectors at a logarithmic clock

31 December 2026 · Proof for review · [Spatial shift](WILSON_SHIFT_MESH.md) · [Many insertions](WILSON_SHIFT_INFRARED.md) · [Diagonal isolation](WILSON_DIAGONAL_ISOLATION.md) · [Finite checks](scripts/check_wilson_ray_volume.py) · [Record](data/wilson_ray_volume.json)

For a test on the sum over all odd first momentum labels that avoids the earlier pressure assumption, see [staggered insertions](WILSON_RAY_STAGGER.md).

## 1. A volume test on the original Wilson cubes

Use the defining $SU(2)$ family, accepted hierarchy, selected mass $m$, ordered limits and transfer conventions of [the many-insertion proof, §§1–5](WILSON_SHIFT_INFRARED.md). Write $L=PD$ with $P$ divisible by four, $D$ ticks per unit, $Q$ the axial transfer in Perron units, $\lambda_i>0$ its positive eigenvalues and $m_i\in(\mathbb Z/L)^3$ the simultaneous translation labels. Put
$$
 E_i=-D\log\lambda_i,\quad z(s)=\sum_i e^{-s E_i},\quad
 z_v(s)=\sum_{i:m_i=v} e^{-s E_i},\quad p_j=e^{-P E_j}/z(P).
$$
Clocks here are physical. Use one and the same coefficient and mesh for every finite comparison. For translation by $h$ ticks along axis one set
$$
 \mathcal Z_h(s)=
 \max_{v:\, |1-\exp(2\pi i h v_1/L)|\ge 1} z_v(s),\qquad
 H=1+\log(1+\log z(P/3)).
$$
The maximum of the empty family is zero. The clock $P/3$ is spectral. Let $|h/D-P/2|\to0$ in the ordered limits, including $h=L/2$ exactly. The quantity $\mathcal Z_{L/2}$ uses only odd first momentum labels.

Fix $k=2^l\ge2$ and $b>km$. On sufficiently large retained periods and sufficiently late full meshes there, there exists a set of initial columns of probability at least $c>0$ such that, for **each** such column $j$ and **each** sign $\pm$, some momentum $v$ satisfies
$$
 \begin{split}
 (-1)^{v_1-m_{j,1}}&=\pm 1,\qquad
 |2\pi(v-m_j)_{\rm pr}/P|_\infty\le C,\\
 \#\{i:m_i=v,\ E_i-E_j<b\}&\ge
                c\,P^{3(k-1)}H^{-3k}.
 \end{split}                                                        \tag{1}
$$
For this assertion require $H/P$ sufficiently small, by a fixed constant depending on the chosen signal and $k,b$. In particular this holds for $H=o(P)$. The constants can depend on $k,b$ and the hierarchy. Either parity is well-defined because $L$ is even.

For the chosen $h$ one of these labels qualifies in the maximum. Indeed its phase is within $C|h/D-P/2|$ of one of the two opposite phases $\pm e^{2\pi i h m_{j,1}/L}$, one of which is at least $\sqrt{2}$ from one. Thus for all $0<s<P$,
$$
 \boxed{\displaystyle
 \mathcal Z_h(s)\,\frac{z(P-s)}{z(P)}
       \ \ge\ c' P^{3(k-1)} H^{-3k} e^{-sb}.}                         \tag{2}
$$
Multiply the columnwise bound by $p_j$ and sum, using $\mathbb E_p e^{sE_j}=z(P-s)/z(P)$. This factor concerns just an $s$-length shortening of the thermal clock. The estimate costs no count of initial columns. For integer $sD$ one can also replace $\mathcal Z_h(s)$ by $384 z_{\rm inv}(s)$ using [the finite symmetry comparison](WILSON_SHIFT_INFRARED.md#5-low-energy-counting).

For example let $s\sim\alpha\log P$ with $\alpha>0$. Suppose on arbitrarily large retained periods with arbitrarily late full meshes there that
$$
 H\le P^{\delta+o(1)},\qquad
 \mathcal Z_h(s)\,z(P-s)/z(P)\le P^A,\qquad 0\le\delta<1.              \tag{3}
$$
Then $m\ge 3(1-\delta)/\alpha$. Otherwise choose $m<m'<3(1-\delta)/\alpha$, take $b=km'$ and increase the **fixed** power of two $k$ until $3k(1-\delta)-3-\alpha b>A$. The special case $\delta=0$ permits $\log z(P/3)$ to grow like any fixed power. The near-thermal ratio in (3) is polynomial, for example, when $\log(z(P/3)/z(P))=O(P)$ by log convexity. One can replace this ratio condition by a fixed uniform upper bound on $E_j$ outside a set of probability $o(1)$ and use (1) directly.

This is a sufficient test. No polynomial upper bound on these shifted sectors at the required couplings is asserted. It is an alternative to proving the uniform loss of [the shift argument](WILSON_SHIFT_MESH.md), without a claim that (3) controls the full shifted deficit. The thermal rank of [the many-insertion test](WILSON_SHIFT_INFRARED.md#1-what-follows-on-the-accepted-hierarchy) can be large even when the short change of clock has little effect on the partition function.

## 2. Which signed insertions can be bounded

The new ingredient is a square taken **in each source column** for the actual smeared fields. It needs a coarse diagonal-clock estimate even though the original torus closes with a shift in this clock. We give details because kernel domination by a uniform supremum of the fields is unavailable.

Use the [template choice and full-mesh argument](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound). Choose a finite combination of strict positive-time words, with independent smooth smearing of each letter. Approximate their centers by a common sufficiently fine fixed grid $r\mathbb Z^4$, $r=1/D_{m_0}$, and shrink each smearing support to within $r/8$ of its center. This can preserve any strictly positive reflected spectral signal of an open interval by norm approximation. Take $r$ small compared with the strict internal distances, time margins and all fixed padding used below. Allow the finite list of signed coordinate permutations, conjugations and ordinary integer translations.

Here is the repeated-product estimate used below. On the ordinary $P^4$ cube take $n$ such independently integrated letters whose centers lie on this grid and are mutually separated on the torus by at least $4r$ in maximum distance. Then the normalized expectation is bounded by $C^n$ on late full meshes, for all the finite lists used at each $P$. In particular $n$ can grow with $P$. To see this on the refined meshes, put a centered cell of side $r$ at each grid site. There is at most one insertion in each. The stencil fits eventually. Apply the ordinary Wilson chessboard inequality with empty cells set to one. For a letter displaced within its small cell the finer centered tiling and integer slide of [the thermal-hole proof, §2](WILSON_THERMAL_HOLE.md#2-a-uniform-column-estimate-from-time-repetitions) bound the root of its repeated array uniformly. In detail, choose an embedded finer cell side much smaller than the wall margin at one fixed level, beyond all the centered thresholds for these finitely many labels. Bracket the insertion by adjacent fine centers in each direction. The reflected-array root is log convex under integer sliding inside the bracket by chessboard reflection. Maximize at the endpoints successively, then use the finer centered bound with unit tests at every other fine cell. The number of occupied small cells equals the number of repeated large cells. The fixed smearing sums have bounded absolute total weights. These steps give $C^n$.

At a fixed retained $P$ every list here is finite. Recenter the torus so the cell walls, rather than the centers, lie at its seams, using a fixed embedded finer translation if necessary. Odd subdivisions permit a translation within $r/16$ of a half cell. The independently smeared supports fit strictly inside and avoid all coincidences. Thus this particular test is suitable in the sense of YM/Extraction/Patch.lean, and the full ordered convergence of YM/Extraction/Limits.lean and the accepted witness gives its mesh limit there. It equals the refined-mesh limit. Increase $C$ once for slack and take the maximum threshold for the finite lists at this $P$. This step concerns fixed translated patterns at each period. We will remove the moving real grid point by translation of its own slab before using this argument.

We use the [two-height Wilson diagonal wall identity](WILSON_INTERIOR_CONTINUATION.md) as in [diagonal isolation, §§2–3](WILSON_DIAGONAL_ISOLATION.md). For an axial spatial coordinate $x$ use $d_\pm=(t\pm x)/2$. The $d_+$ clock has length $P/2$, transverse period $P$ and a half-period unitary closing. Its unshifted comparison has periods $(P/2,P/2)$ and $(P,-P)$ in $(t,x)$. The same statements hold after reversing $x$. The free diagonal transfer is positive, and reflection in the clock wall gives the adjoint of a padded insertion. These are properties of the original Wilson integral. In particular the diagonal square straddling a wall couples two reflected paths with a positive class-function kernel, as in [the wall factorization](WILSON_PERIODIC_MIRRORS.md). No reflection positivity across the closing shift is used.

Normalize every operator by the **same per-site scalar** that gives $Q$ on the axial $P^3$ slice. Thus any trace over a box receives the scalar to the power of its number of sites. The unmarked rectangular trace $Z(a,b)$ of sides $a,b,P,P$ obeys $Z(a,P)=z(a)$ and $Z(a,jP)\le z(a)^j$ for integer $j\ge1$, by taking the second coordinate as time. The unshifted diagonal trace at length $P/2$ is at most $Z(P/2,2P)\le z(P/2)^2$. Indeed the period lattice above has axial time step $P/2$ with transverse shift $P/2$ on width $2P$. Dropping this unitary in a positive spectral trace gives the inequality.

## 3. Folding a marked diagonal norm back to the original cube

Let $B$ be a slab of fixed integer physical length $\ell$ with margins about a bounded number of the words in §2. All its letters obey the grid and separation condition. In the diagonal case require also that their $(t,x)$ coordinates have a common bounded lift, independently of $P$. Write $K$ for the corresponding free transfer and $\mathcal L$ for the clock period ($P$ or $P/2$). In this section powers of transfer operators are written in physical units, so $K^u$ stands for the power of exponent $uD$. Set
$$
 q=2\lfloor \mathcal L/(1024\ell)\rfloor,\qquad e=\mathcal L/q-\ell.
$$
For large periods $q$ is positive, $q\ell\le\mathcal L/512$, and $\mathcal L/q\le1024\ell$. By [the interpolation inequality (2)](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups),
$$
 \|B K^e\|_q^q \le
      \operatorname{Tr}\big[(B^*B)^{q/2}K^{\mathcal L-q\ell}\big]
                    =:\mathcal N.                                    \tag{4}
$$
For an ordinary clock this is at most $C^q z(P)$ by §2. Indeed the reflected copies are separated by their margins, and the rotations of the spatial axes and the integer wall locations preserve the grid.

For a diagonal clock we claim
$$
              \mathcal N\le C^q z(P/3)^2.                             \tag{5}
$$
The right of (4) is an **unshifted** diagonal trace. Its $q$ copies occupy a short strip along $(1,1)$, with the sign reversed in the other clock. Diagonal reflection exchanges the two coordinates with signs and grid-preserving offsets. Since the initial lift is bounded, the marked region fits inside intervals of lengths $P/64$ in both $t,x$ for large $P$. The copies are separated, including near the seams. The other two coordinates merely have period $P$.

Read this marked trace on the axial $P/2$ by $2P$ rectangle with a shift. Put all marks in a time slab $J$ of width $P/4$ next to, and with a fixed margin from, one of its ends. Place the shift in the free complement. Hilbert–Schmidt Cauchy–Schwarz gives
$$
 \mathcal N\le [\operatorname{Tr}JJ^*]^{1/2} Z(P/2,2P)^{1/2}.
$$
Now $\operatorname{Tr}JJ^*$ has no shift. Its marks lie within $P/16$ in time about the reflecting end and still within $P/64$ in $x$. Read $x$ as time and enclose the marks in a slab $B'$ of width $P/2$ with fixed clearance. The second application gives
$$
 \operatorname{Tr}JJ^*\le [\operatorname{Tr}B'B'^*]^{1/2} Z(P/2,3P)^{1/2}.
$$
The remaining rectangle has sides $P/2,P,P,P$. All marks fit in an axial time slab $C_0$ of integer length $w_0<P/4$ with fixed margins. Hölder and the same interpolation inequality as in (4), now with exponent four, yield
$$
 \begin{aligned}
 |\operatorname{Tr}B'B'^*|
 &=|\operatorname{Tr} C_0 Q^{P/2-w_0}|\\
 &\le \|C_0 Q^{P/4-w_0}\|_4\ \|Q^{P/4}\|_{4/3}\\
 &\le [\operatorname{Tr}(C_0^*C_0)^2 Q^{P-4w_0}]^{1/4} z(P/3)^{3/4}
 \le C^q z(P)^{1/4} z(P/3)^{3/4}.
 \end{aligned}
$$
The last marked trace is on the **original cube**, with $O(q)$ separated letters. Choose all gluing walls at integer physical coordinates with margins, possible as $4\mid P$. The copies remain on the grid and the common per-site normalization cancels exactly at each cut. The total upper bound has factors $z(P/2)^{7/4} z(P)^{1/16} z(P/3)^{3/16}$, proving (5).


## 4. Isolating one word in a column square

We detail the complex comparison to keep the dependence on $H$ explicit. A word here is one of the bounded-support templates in §2, with no uniform bound on its values. In each of two time groups, take a bounded number of these words with integer physical translates. Group one has two subgroups in fixed disjoint strict time slabs, and the other is its adjoint list translated in time. In each subgroup the different slots are macroscopically separated along the designated spatial axis $x$. All letters therefore satisfy §2. Suppose a chosen word in the first group is isolated from the others in that group by distance $\ge R$ in $x$, in terms of the centers, up to bounded offsets. Use $R\le P/2$. Choose the second time origin $u$ at an integer physical coordinate a macroscopic distance from the first. Require all centers from different groups to be separated by $\rho P$ in **both** $t+x,t-x$ modulo $P$ for a sufficiently small fixed $\rho>0$. This is possible for large $P$. Each pair forbids two arcs of length $2\rho P$ before bounded offsets. Choose $\rho$ with the sum of these lengths less than $P/8$ and allow slack for rounding. In particular the two time origins can lie between $P/4$ and $3P/4$ apart.

On the selected word apply a $d$-th difference of physical step **two** in $x$. Leave all other words fixed. We claim the normalized ordinary expectation $C_d$ satisfies
$$
           |C_d|\le C\,\min(1,(H/R)^d)                               \tag{6}
$$
on the ordered tails. The constant depends on the finite templates, $d$ and the slot geometry. At bounded $R$ the constant bound is just §2, provided the translated supports keep the stated separations, as they do below. The following proof modifies [diagonal isolation §§3–4](WILSON_DIAGONAL_ISOLATION.md) for the signed templates.

Before differencing, displace the chosen word by
$$
                  (\delta t,\delta x)=(z_++z_-,z_+-z_-).
$$
With one variable on its real grid, continue the other in the corresponding diagonal clock on $|\Re z_\pm|\le cR$ for a small fixed $c$. The moving word remains separated in each relevant projection. It suffices to consider $R$ above a large fixed threshold. Subdivide the fixed words in that clock into a bounded number of slabs of bounded integer physical widths with free margins, so each can have its right side extended to $\mathcal L/q$ as in §3. Use a separate slab for the moving word. Here are details making these choices uniform.

* With at most $N$ word centers, choose a fixed starting scale $U_0$ far larger than their radii. Among $\binom{N}{2}+1$ consecutive disjoint ranges $[U,MU)$ with scales $U_0,MU_0,\ldots$ and fixed $M>10^6(N+1)$, some range contains no pair distance of the fixed centers in the chosen clock. Join distances below $U$. Each group has diameter at most $NU$ and the groups are at least $MU$ apart. Use an integer width $\ell$ between $4(N+1)U$ and $5(N+1)U$, so even the extensions of §3 fit. The moving word has its own slab and sufficiently large intervening gaps once $R$ exceeds a fixed threshold. In a diagonal clock each fixed group belongs to a single time group, hence bounded projected diameter there implies a bounded common lift in $(t,x)$. In an ordinary clock no such lift is needed.
* Start fixed slabs at integer physical positions. The moving word may be centered in a translated slab. With a fixed value of the other variable on its tick grid its displacement transverse to this diagonal is a pure wall translation. Conjugate the slab by that translation for its Schatten norm. The remaining motion changes just the two free gaps. Thus only fixed patterns enter §3, even though the real motion is first on a fine grid. The two-height displacement keeps the parity of the lattice. Choose the closing seam in an unused free gap, with a fixed unitary identification, lifting a fixed strip across the original seam if needed.
* For a remaining free gap of positive physical real part $a$, apply the Schatten exponent $\mathcal L/a$. Its norm, including any imaginary power, is the unshifted trace at $\mathcal L$ to the power $a/\mathcal L$. Equations (4)–(5), Hölder and the unitary closing bound the entire continued trace, after division by $z(P)$, by $C z(P/3)^2/z(P)$ in a diagonal clock. The reciprocal exponents sum to one. An axial continuation when the moving word is isolated in $x$ costs just $C$ by the axial version of (4). Here the remaining words may have coincident $x$ projections, since §2 applies after grouping them.

For clarity fix $P$ and take any sequence of meshes with $H$ bounded. Pass to a subsequence with $H\to H_0$. Bounds with $H\le 2 H_0$ suffice. The two separate diagonal continuations have log modulus at most $C e^{2H_0}$. On an interior real square the grid limits are equicontinuous by the separate Cauchy estimates. Extract a uniform limit on the grids by compactness and continue it in either variable with the other real by normal families. After scaling to the unit square, the two-dimensional Chebyshev coefficients are bounded by $C\exp(C e^{2H_0})\sigma^{-\max(i,j)}$ on moving the contour of the larger index, for a fixed $\sigma>1$. Summing in the product of ellipses of parameter $\sigma^{1/4}$ gives a joint continuation. Restrict to $z_+=z/2,\ z_-=-z/2$, so this continues the pure spatial motion with all step-two values unchanged. The resulting function $f$ has $\log |f|\le C e^{2H_0}$ on a square of radius $\eta R$ for a fixed $\eta>0$.

Set $b_0=R/(K_0 H_0)$, $h_0=\eta R/2$ with $K_0$ large. On $\Re z=\pm b_0$ the moving mark clears the repeated projected center in the second time group and all the other centers. Assume $b_0$ larger than the fixed threshold for the preceding slab construction and $8d$. Otherwise use the real bound in (6) with an increased constant. The axial continuation in neighborhoods of these two lines has modulus at most $C$ by the third bullet, agreeing with $f$ by the real grid values and uniqueness. In the rectangle $|\Re z|\le b_0,\,|\Im z|\le h_0$, majorize $\log |f|$ by
$$
 \log C+C'\sqrt2\,e^{2H_0}
       \cos\frac{\pi\Re z}{4b_0}\,
       \frac{\cosh(\pi\Im z/(4b_0))}{\cosh(\pi h_0/(4b_0))}.
$$
This harmonic function dominates on all four edges and is uniformly bounded on $|z|\le b_0/2$ by taking $\pi\eta K_0/16>3$ and $h_0\ge b_0$. Cauchy's derivative bound integrated over the difference steps proves (6) in the limit. The constant can be enlarged to give (6) on late meshes. Indeed any violating sequence at a fixed sufficiently large $P$ has bounded $H$ by the uniform real bound, hence has the subsequence just treated. All center lists at fixed $P$ are finite. No uniform rate in the mesh limit is needed.

## 5. Forcing relative parity and rank in a single column

Take $m<a_0$, $ka_0<a<b$. Use the signal construction of [the many-insertion proof, §3](WILSON_SHIFT_INFRARED.md#3-a-large-trace-at-a-fixed-delay), replacing each spatial factor by $(1-U_i^2)^d$ with $d=4k$ and $U_i$ unit physical translation. The zero planes are now $p_i\in\pi\mathbb Z$, still null on the positive spectrum by the same orbit argument. For each admissible tuple $\mathbf x$ let $F_{\mathbf x}$ be its kernel of physical width $w$ with free margins, and set
$$
 V_{j,\mathbf x}(i)=\lambda_j^{-wD}(F_{\mathbf x})_{ij},
 \quad
 B_j(t;\mathbf x,\mathbf y)=\sum_i
       \overline{V_{j,\mathbf x}(i)} V_{j,\mathbf y}(i)e^{-t(E_i-E_j)} .
$$
Here and below $Q$ powers again use tick exponents when written explicitly. Take $t$ a large fixed even integer. Write $M=P^{3k}$. There is a collection $\mathcal X$ of $O(M)$ tuples with
$$
 \sum_{\mathbf x\in\mathcal X}\mathbb E_p B_j(t;\mathbf x,\mathbf x)
             \ge c_0 M e^{-ka_0t},\qquad
 \sum_{\mathbf x\in\mathcal X}\mathbb E_p B_j(0;\mathbf x,\mathbf x)
             \le C_0 M .                                            \tag{7}
$$
Here the lower constant is independent of the choice of large fixed $t$. Indeed apply spatial reflection to the sum of time pairings repeatedly as there, first with first coordinates in $[J,2J)$, $J=\lfloor P/(8k)\rfloor$. The resulting first coordinates lie between $J$ and $(3k-1)J$, with different slots separated by at least $2J$. Discard tuples with any two centers close in either other spatial coordinate, choosing the fixed relative exclusion small enough after $t$ is fixed. The upper bounds follow from §2 or the compact-group bound of the cited proof. Partition into finitely many classes so that in each axis distinct slots across a class have separation at least $cP$ and each slot has diameter less than $cP/10$.

For $A=F_{\mathbf x}^*Q^{tD} F_{\mathbf y}$ and $u_0=(2w+t)D$,
$$
 \mathbb E_p |B_j(t;\mathbf x,\mathbf y)|^2
    \le z(P)^{-1}\operatorname{Tr}
       [A^* Q^{u} A Q^{L-2u_0-u}] .                                  \tag{8}
$$
Indeed the diagonal terms are the left side, since $B_j=\lambda_j^{-u_0}A_{jj}$, and the other terms are nonnegative. Choose $u$ in ticks with both free gaps positive so the two groups satisfy §4. The time offset can be an integer physical length. The time origins differ by a bounded adjustment to $u/D$, which can be included in that choice. All letters within a group are separated by time margins or by their different slots. The right side is an ordinary product in which (6) applies after expanding all but the indicated difference.

There are two uses.

1. At zero delay within each class take $R$ the maximum same-slot displacement in any spatial coordinate. The maximizing word is isolated in that axis up to bounded offsets. The small-distance bound follows from §2. Summing (6) on the $3k$-dimensional tuple grid gives
$$
       \mathbb E_p\sum_{\text{classes }X}
            \| B_j(0)|_{X\times X}\|_{\rm HS}^2
                   \le C M H^{3k},                                   \tag{9}
$$
since $d>3k$. No bound on a matrix entry of a single predetermined column is asserted.
2. At delay $t$ compare $\mathbf x$ to $\mathbf x'$ with **every** center translated by $P/2$ in axis one. The first-axis ranges above imply isolation of a chosen word by $c_kP$. Hence
$$
 \mathbb E_p\left| \sum_{\mathbf x\in\mathcal X}
                  B_j(t;\mathbf x,\mathbf x')\right|
               \le C_t M (H/P)^{d/2}.                               \tag{10}
$$
The sum inside has precisely the factors $(-1)^{m_{i,1}-m_{j,1}}$ in the diagonal sum in (7). The absolute value **before** the thermal average matters here.

For each sign let $W_j^\pm(t)$ be the diagonal sum in (7) in column $j$ restricted to that relative parity and to $E_i-E_j<a$. Choose $t$ so the discarded high part has mean at most $C_0 M e^{-at}\le c_0 M e^{-ka_0t}/8$. By (7), (10) and the identity for the minimum of two numbers,
$$
                  \mathbb E_p\min_\pm W_j^\pm(t)\ge c_t M
$$
once $H/P$ is sufficiently small. Pass to zero delay without any bound on the absolute initial energies. Indeed for $A_j(2t)$ the unrestricted diagonal sum at $2t$, Cauchy–Schwarz gives
$$
 \min_\pm W_j^\pm(t)\le
       \sqrt{ A_j(2t)\min_\pm W_j^\pm(0)},\qquad
                  \mathbb E_p A_j(2t)\le C_t M .
$$
Averaging again shows $\mathbb E_p\min_\pm W_j^\pm(0)\ge c'_t M$.

Restrict also to $|2\pi(m_i-m_j)_{\rm pr}/P|_\infty\le C_1$. The discarded mass in thermal mean is $O(M/C_1^2)$ by the rescaled smooth one-tick test difference of [the many-insertion proof, §5](WILSON_SHIFT_INFRARED.md#5-low-energy-counting). Specifically, simultaneous translation and subtraction multiplies the entries by $D(e^{ip_a/D}-1)$ after rescaling, of modulus at least $2|p_a|/\pi$ on the principal zone. Expand the product difference into one changed smooth test at a time. Its absolute smearing weights are uniformly summable and the ordinary squared norms stay bounded by the compact-group argument there. Choose $C_1$ large enough to retain a positive lower mean. Also $\mathbb E_p A_j(0)^2\le C M^2$ by (8) on the diagonal and §2. Cauchy–Schwarz therefore gives a set of positive probability on which **both** restricted zero-delay sums are at least $cM$. By Markov applied to (9) retain a set of probability at least another positive constant on which the sum in (9) is at most $C M H^{3k}$ as well.

For one such $j$, in each class project the vectors $V_{j,\mathbf x}$ to the terminal rows obeying the sign, energy and momentum restrictions. The projected Gram matrix is positive and bounded in positive order by the original Gram. Its squared Hilbert–Schmidt norm is no larger, by eigenvalue monotonicity. The block diagonal sum over classes has trace at least $cM$, hence rank at least $c'M/H^{3k}$ by (9) and Cauchy–Schwarz. Its rank is at most the fixed number of classes times the number of available terminal rows. There are at most $C P^3$ possible terminal momentum labels for this $j$. One of them has the multiplicity in (1). Do this separately for the two signs in the same column. This proves (1) and (2).

## 6. Scope and checks

The diagonal folding and the two parities above use the actual Wilson law with its positive transfers and the separated primary controls of the stated accepted hierarchy. The lower bound concerns many terminal states in **one** momentum sector in each of two relative parities. A bound just on the number of local field labels would not estimate these multiplicities. At present the upper bound (3) and a volume-uniform Wilson loss remain open.

~~~sh
python3 -B -W error scripts/check_wilson_ray_volume.py | diff -u data/wilson_ray_volume.json -
~~~

The finite checks exercise the tilted period lattice, folding powers, diagonal-in-a-square inequality, parity choice, projected Gram rank and the volume exponents. They do not supply the Wilson upper bound or check continuum reconstruction.

