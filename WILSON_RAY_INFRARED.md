# Many low-energy transitions from a single thermal state

31 December 2026 · Conditional infrared inequalities · [Rank argument](WILSON_SHIFT_INFRARED.md) · [Diagonal isolation for bounded readings](WILSON_DIAGONAL_ISOLATION.md) · [Checks](scripts/check_wilson_ray_infrared.py) · [Record](data/wilson_ray_infrared.json)

The [odd-trace alternative](WILSON_RAY_STAGGER.md) counts all odd first momentum labels without the earlier pressure bound.

## 1. Result and hypotheses

Use the actual defining $SU(2)$ isotropic Wilson cube and the accepted reconstruction of [the pair proof](WILSON_PAIR_MULTIPLICITY.md). Write $P$ for the physical side, $D$ for the ticks per unit, $L=PD\in4\mathbb N$. Keep the prescribed coefficient unchanged throughout each comparison. Use the retained **refined** meshes where the primary chessboard estimates hold, then the retained periods. All bounds on a subsequence below concern fixed periods first with arbitrarily late meshes there, then arbitrarily large such periods. No uniform rate in this ordered convergence is assumed.

Use physical clocks for $z(t)=\sum_i e^{-t E_i}$ and $z_{\rm inv}(t)$, with logarithmic energies $E_i$ relative to the Perron level, and $p_i=e^{-P E_i}/z(P)$. The invariant space is fixed by all spatial translations, center flips and signed spatial permutations. Write $N_{\rm inv}(g)$ for its count strictly below $g$. Define **raw** traces $Z$ on the cube and $Z_2(l)$ on the rectangle with axial lengths $l,2L,L,L$ in **ticks**. At a fractional clock use the positive spectral power. Set
$$
   W=\tfrac34\log Z_2(L/3)-\tfrac12\log Z,\qquad
   s_*=\lfloor L/3\rfloor/D .
$$
The subtraction is independent of a constant per lattice site. In §2 we prove
$$
         0\le W\le \tfrac32\log z(s_*)-\tfrac12\log z(P).            \tag{1}
$$
Suppose $W\le W_P$ on the indices under test, and set $J_P=1+\log(2+W_P)$. For instance a bound $W_P=P^A$ costs only $O_A(\log P)$. This is a statement about log partition functions, so exponential growth of the underlying ratio is allowed.

Let $m$ be the selected physical mass. For each **fixed** dyadic $k\ge2$ and $b>km$ there exist constants $c,\eta,B>0$ on the ordered tails with this property. With thermal probability at least $\eta$ over the initial eigenstate $j$, there is one terminal momentum label at which at least
$$
                        c P^{3(k-1)}/J_P^{3k}                        \tag{2}
$$
states satisfy $-B/P<E_i-E_j<b$. The momentum differs from the initial one by at most a fixed physical constant in the principal zone. One can count just nonzero matrix entries of the product probes in §3. There is **no thermal source rank factor** and no absolute-energy assumption in (2).

If in addition for some fixed $E_*\ge0$ one has $\Pr_p(E_j>E_*+\delta)\to0$ for every $\delta>0$, it follows that
$$
 \begin{aligned}
 N_{\rm inv}(g)&\ge c_g P^{3(k-1)}/J_P^{3k} &&(g>2(E_*+b)),\\
 z_{\rm inv}(s)&\ge c' P^{3(k-1)} J_P^{-3k} e^{-s(E_*+b)}
                                     &&(sD\in\mathbb N_{>0}).
 \end{aligned}                                                       \tag{3}
$$
Here and below one takes a little slack in $b$. In particular the following conclusions hold.

* Under $\log z(s_*)=o(P)$ and $m=0$, the invariant count at **each** fixed positive energy grows faster than every fixed power of $P$. More quantitatively $N_{\rm inv}(g)=O(P^A)$ cofinally gives $m\ge g/(2k)$ if $3(k-1)>A$.
* Under $\log z(s_*)=O(P)$ a cofinal polynomial upper bound on $z_{\rm inv}(s)$ at $s\sim\alpha\log P$ gives **$m\ge3/\alpha$**, regardless of the two implied constants. The same follows with the raw ratio $Z_{\rm inv}(s)^2/Z_{\rm inv}(2s)$, which dominates $z_{\rm inv}(s)$.

Indeed
$$
       \Pr_p(E_j>u)\le
              e^{-(P-s_*)u}z(s_*)/z(P).
$$
Thus the first case allows $E_*=0$, the second some finite $E_*$. In both cases $J_P=O(\log P)$. In the second test put $b=km'$ with $m<m'<3/\alpha$. The exponent in the lower bound on $z_{\rm inv}(s)$ is $k(3-\alpha m')-3-\alpha E_*+o(1)$, made arbitrarily large by taking fixed $k$ sufficiently large.

The [previous many-insertion result](WILSON_SHIFT_INFRARED.md) required a thermal rank factor for primary fields. Its bounded-reading refinement required separate access to a low-energy signal using bounded raw readings. The argument here uses the primary fields themselves. The essential new bound is §2, which permits complex motion on a diagonal even for these unbounded insertions. The actual upper bounds on the Wilson traces in these tests remain unproved.

## 2. A diagonal bound from copies on the original cube

All traces in this section use raw weights. Let $Q$ be the ordinary axial transfer, with Perron value $\Lambda$. Let $R$ be the axial transfer at doubled spatial length in coordinate $x$. Thus $Z_2(l)=\operatorname{Tr}R^l$. For integer $l$ reading the doubled axis as time gives $Z_2(l)\le (\operatorname{Tr}Q^l)^2$ by the power sum inequality. At $L/3$ interpolate the two adjacent integer bounds by log convexity. The linear part gives exactly $(2L/3)\log\Lambda$ and the remaining part is at most $2\log z(s_*)$. This proves the upper bound in (1).

In the plane $(t,x)$ use the two-height diagonal transfer $T$ in direction $(1,1)$, with transverse period $L(1,-1)$ and unchanged spectator periods. The other choice follows by reflection. For clarity, the [diagonal transfer construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights) splits a face crossing the height wall into two transports $u,v$ on the same oriented chord. For real unit quaternions and standard Gaussian $G$ in four dimensions the face weight is
$$
       e^{-\beta(1-u\cdot v)}
         =\mathbb E_G e^{\sqrt\beta G\cdot u-\beta}
                       e^{\sqrt\beta G\cdot v-\beta}.
$$
Store $G$ and transverse links on the wall. Other faces lie in a strip or a wall. Divide the latter weights equally. Reflection in a height wall fixes the chord, and adjacent strip kernels are adjoints. The two-height operator is positive semidefinite and has a nonnegative kernel. The same cutting rule applies to insertions inside slabs, and the adjoint reflects the insertions and conjugates them. After sewing, integration restores the original Wilson weights. Height changes by two per diagonal tick.

The cube has diagonal clock $l_0=L/2$ with a closing translation by $L/2$ transverse steps. The **unshifted** diagonal trace at $l_0$ has axial periods generated by $(L/2,L/2)$ and $(0,2L)$ because subtracting twice the former from $(L,-L)$ gives $(0,-2L)$. Thus
$$
 Z\le\operatorname{Tr}T^{l_0}
       \le Z_2(L/2)\le Z_2(L/3)^{3/4}Z_2(L)^{1/4}
       \le e^W Z .                                                   \tag{4}
$$
The first two comparisons drop unitary closings. The third interpolates the clock. This gives the lower bound in (1).

Fix a sufficiently deep level with physical cell side $r=1/D_0$ and let $d=rD$, an odd integer on the refinement. For the finite list of primary labels and their signed orientations use the centered chessboard input of [the pair proof §2](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound). Its following consequence will be useful. For distinct points of one translate of the $d$-tick grid in **all four coordinates**, the absolute ordinary expectation of any product of those point insertions is at most $C_r$ to their number. Mark their cells of the centered tiling, filling the others with one. Pull each chosen label back by the prescribed signed orientation and conjugation. The point is at its cell center, and the normalized root tests are bounded by the same fixed constant. This is precisely where the refined mesh and the common grid are used.

Put $q=2\lfloor P/(512r)\rfloor$, so $l_0/q$ is about $128d$. Center a one-letter diagonal kernel $B$ at the desired lattice site. Use width $a=2d$ or $3d$ diagonal ticks so the two bounding walls are at even heights. The distance in height from the center to each wall is $a$, and its parity can match either center parity. For fine meshes the stencil is strictly inside. The [one-sided Schatten inequality](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) gives
$$
 \|B T^{l_0/q-a}\|_q^q
       \le \operatorname{Tr}(B^*B)^{q/2}T^{l_0-qa}.                  \tag{5}
$$
It follows by interpolating $X^{qz/4}Y^{qz/4}$ between operator and Hilbert–Schmidt norm at $z=2/q$, with $X=B^*B$ and $Y=T^{2(l_0/q-a)}$. There is an identical estimate for left padding.

The right side is a marked unshifted diagonal trace. The $q$ centers have spacing $(a,a)$ in the chosen plane and span at most $3L/256$ in each axial coordinate. Move their common origin to fit in the interior of an ordinary time slab of width $b_0=d\lfloor L/(8d)\rfloor$, with margins. This is possible on the twisted axial rectangle in (4). Use axial boundaries at integer multiples of $d$ relative to the first center. Let $C$ be the resulting time kernel on the doubled spatial slice. Hölder with inverse exponents $1/4,3/4$ and then (5)'s one-sided inequality applied at axial length $L$ bound the marked trace by
$$
       [\operatorname{Tr}(C^* C)^2 R^{L-4b_0}]^{1/4}
                          Z_2(L/3)^{3/4}.                           \tag{6}
$$
Indeed extend the occupied slab on the right to $L/4$ ticks. The remaining $L/4$ ticks cost the $4/3$-norm, and the twist has norm one. All four copies in the first trace retain the same short span in $x$.

Now read $x$ as time in this first trace, of period $2L$ with no twist. Put all marks in an $x$ slab of width $b_0$ with aligned boundaries as before, obtaining a kernel $A$. Extend this slab on the right to $L/2$ ticks. Hölder with exponents $2,2$ gives
$$
       \operatorname{Tr}(C^* C)^2 R^{L-4b_0}
          \le [\operatorname{Tr}(A^* A) Q^{L-2b_0}]^{1/2}
                            [\operatorname{Tr}Q^{3L}]^{1/2}
          \le C_r^{4q} Z^2.                                       \tag{7}
$$
The first factor under a square root is the original cube with $8q$ distinct points on a single translated $d$ grid. The first diagonal repetition produces distinct centers. The four time copies occupy disjoint slab interiors, then the two spatial copies occupy disjoint spatial interiors. The reflections preserve grid alignment, and diagonal reflections on labels are signed permutations. Apply the chessboard consequence above and $\operatorname{Tr}Q^{3L}\le Z^3$. The powers of raw normalization in (6)–(7) give $C_r^q Z e^W$ on the right of (5).

Splitting the padding arbitrarily between the two sides preserves this bound by three lines, moving the free powers from left to right, with imaginary powers contractive. Thus a smoothed letter on a fixed ball of radius less than $r/10$ fits a common width $l_0/q$. Use the norm triangle inequality for the sum of point insertions with bounded total absolute quadrature weight. No alignment of the **different smearing variables** is required. All grid copies in (7) came from a single point.

For a fixed number of letters separated by at least $1000r$ in the projected diagonal physical clock $(t\pm x)/2$ modulo $P/2$, apply Schatten Hölder with these padded kernels. A free diagonal power $T^{s+iy}$ costs at most $(Ze^W)^{s/l_0}$ in norm $l_0/s$ by (4). Therefore the normalized original cube expectation under complex motion of whole groups in this direction is bounded by
$$
                         C e^W                                      \tag{8}
$$
as long as the real gaps accommodate the padded letters. The constant depends on the fixed templates. Holomorphy follows from positive spectral powers on the free gaps, and the closing translation costs one. All total lengths on the real grid are exact. Fractional padding is just a subdivision of the free powers. No retuned auxiliary family is used.

## 3. A grid for the actual primary signal

Choose $m<a_0$, $ka_0<a<b$. Use the probe and product construction of [the rank proof §§3–5](WILSON_SHIFT_INFRARED.md#3-a-large-trace-at-a-fixed-delay) with the following minor choices.

1. Choose the points of each monomial in generic position also under all six projections $(t\pm x_i)/2$. Require distinct projections even in the union with its time reflection. This excludes only finitely many proper hyperplanes from each open separated placement set. The strict positive-time span stays total by continuity. A single monomial suffices, since otherwise the entire span would miss the nonzero open energy band. Use order $d_1=4k$ differences with **step two** in each spatial axis. They preserve a signal since the positive-energy mass of the planes $p_i\in\pi\mathbb Z$ vanishes as in the rank proof. One may exclude the finitely many additional ties between the projections of the translated copy and the reflected translated copy in every term of the expansions. Decrease $r$ and then the smearing radii so all these separations exceed $2000r$. This does not remove the open-band signal.
2. Call this differenced probe $G$. Each product $F_{\bf x}$ of $k$ spatially translated copies or their axis-one reflections has a common time slab $wD$ ticks. Use only a physical integer grid of step $H_0$ larger than 100 times the full template diameter and all its fixed offsets from the center. In the reflection doubling of the rank proof take the first interval width $H=H_0\lfloor P/(8k H_0)\rfloor$ and start in $[H,2H)$. Other coordinates may start on that same grid in $[0,P/8]$. The count stays comparable to $P^{3k}$. After doubling the first coordinates still lie in $[H,(3k-1)H]$. Keep macroscopically separated centers in each axis and use classes of small cubes as there. In particular different slots are also separated by $cP$ **modulo $P/2$** in every axis, even for two different tuples within a class. Shrink the class cubes enough that a displacement in one slot is much smaller than these separations.

For clarity write $Q_0=Q/\Lambda$, $\lambda_i=e^{-E_i/D}$. Use the same symbol $F_{\bf x}$ for its kernel in these units. At fixed lag $t$ the correlation
$$
 A_{\bf x}(t)=\sum_{ij}p_j \lambda_j^{-2wD}
               |(F_{\bf x})_{ij}|^2 e^{-t(E_i-E_j)}
$$
is bounded uniformly by the compact-group estimate of the rank proof §2. Before discarding tuples, the sum of these nonnegative correlations is at least $c_0 P^{3k}e^{-ka_0t}$ for every fixed even lag on a suitable tail. This is repeated spatial reflection positivity on the sum of one-center time pairings. First choose a large fixed $t$ so the loss at $E_i-E_j\ge a$ is small by $e^{-at}A_{\bf x}(0)$. Then choose the geometric discards small as in the rank proof. At the opposite endpoint $d_0=P-2w$, cyclicity gives $A_{\bf x}(d_0)=z(P)^{-1}\operatorname{Tr}(F_{\bf x}F_{\bf x}^*Q_0^{d_0D})$. This is a fixed compact reverse pairing in each spatial group, uniformly bounded by the same estimate. Discard $E_i-E_j\le-B/P$ at a cost per tuple at most $e^{-B(d_0-t)/P}A_{\bf x}(d_0)$, made sufficiently small by a large fixed $B$. The multiplier on the surviving band is at most $e^{Bt/P}$, eventually at most two. Finally a fixed compact range of principal momentum **differences** suffices by the rescaled one-tick derivative argument of that proof §5. Pigeonhole one of finitely many tuple classes. Thus for $N=P^{3k}$ and a fixed $C_0$ on this class,
$$
   \sum_{\bf x}\sum_{ij}^{\prime} p_j \lambda_j^{-2wD}
                    |(F_{\bf x})_{ij}|^2\ge cN,                    \tag{9}
$$
where the prime means $-B/P<E_i-E_j<a$ and principal physical momentum difference of maximum norm at most $C_0$. The class may depend on the cutoff. The parameters in (9) are independent of it.

## 4. Separating the duplicate rows

Define a positive Gram matrix per initial column by
$$
  K_j({\bf x},{\bf y})=\lambda_j^{-2wD}
                           (F_{\bf x}^*F_{\bf y})_{jj}.
$$
We claim the ordered upper estimate
$$
               \sum_j p_j\operatorname{tr}K_j^2
                       \le C N J_P^{3k}.                            \tag{10}
$$
For $B_0=F_{\bf x}^* F_{\bf y}$, $v=L/2-2wD$, the diagonal part of a sum of squares gives
$$
    \sum_j p_j |K_j({\bf x},{\bf y})|^2
       \le z(P)^{-1}\operatorname{Tr}(B_0^* Q_0^v B_0 Q_0^v).        \tag{11}
$$
There are two rows centered at times $0,P/2$. At zero the negative marks are $\bf x$, positive marks $\bf y$, and at $P/2$ the opposite. Let $R_0$ be the maximum absolute coordinate discrepancy between the two tuples. We show the right side of (11) is bounded in mesh upper limit by
$$
            C\min\{1,(J_P/(1+R_0))^{d_1}\}.                        \tag{12}
$$

**A straight-axis bound for the other slots.** Work in a maximizing spatial coordinate $x$. A slot consists of four patterns in (11) with its two projected center positions inside its own small cube. Give each slot a slab of width $u$ within two ticks of $L/(2q_1)$, centered around that cube in coordinate $x$, with both positions in its central half. Take $q_1$ sufficiently large even and fixed, and the class cubes much smaller than $P/(100q_1)$ as in the rank proof §4. Extend each slab to $L/q_1$ on the right. By the one-sided inequality it suffices to bound the normalized ordinary trace with $q_1$ alternating copies of that slot inside consecutive slabs of width $u$.

Apply time reflection Cauchy–Schwarz at the two rows. The positive half contains only the $\bf y$ marks of this slot, the negative half only $\bf x$. Each resulting squared norm therefore contains $q_1$ macroscopically separated spatial centers, each with **two compact temporal groups**, one around each seam. To bound this configuration use time as clock and enclose each row in a fixed integer physical width with margins. Pad that row to $L/4$ ticks on the right in Schatten norm four. The one-sided inequality reduces its normalized fourth power to four adjacent copies of that **one row**. These now have $q_1$ spatial centers with a fixed compact pattern at each center. The [compact-group bound](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups) applies since these centers have spatial separation at least $P/(5q_1)$. Their absolute positions may move with the cutoff. Recenter each group when applying the compact-group argument. The remaining free time powers are covered by Hölder. Thus each slot costs at most $C z(P)^{1/q_1}$ in the spatial norm. This proves the constant bound in (12), including bounded $R_0$.

**Vary two positions.** For large $R_0$, select a maximizing slot. Expand all differences except the $d_1$-th difference in axis $x$ on its first negative mark. Keep the original undifferenced pattern there. Translate this pattern and the **other first-row pattern of that same slot** independently by $z_1,z_2$ along $x$. These displacements are measured from their actual centers including any fixed translations in the expanded term. All copies in the second row remain fixed. We need the derivative in $z_1$ at bounded real $z_1$ with $z_2=0$. The second variable is used to remove the other projected tie when bounding the analytic function.

Here are details of the limiting continuation, always at a fixed large $P$. Use real grid displacements in the two diagonal directions for each of the two patterns, four parameters altogether. The steps are $1/D$ along $(1,1)$ or $(1,-1)$. On a box of radius $c_1 R_0$ in these four parameters with $c_1>0$ sufficiently small, both projected diagonal readings meet the separation requirements of (8). Different slots are separated modulo $P/2$ in $x$. The opposite time row shifts the projected height $t\pm x$ by $P/2$ modulo $P$, and all positions in each coordinate occupy intervals of length at most $3P/8$. Within one slot two centers with distinct projected $x$ coordinates are separated by at least $H_0$ before fixed offsets, while equal ones have the strict template separations in §3. Only the maximizing slot moves, and there the discrepancy is $R_0$. Thus (8) gives separate analytic continuations of each parameter into a complex disc of radius $c_2 R_0$ around each point of a smaller box when the other three are fixed on the grid. Use the relevant diagonal as clock, leaving transverse shifts and the closing unchanged.

Along a subsequence at fixed $P$ these grid functions converge uniformly on the smaller real box after interpolation, by the separate Cauchy bounds and compactness. The resulting function is separately analytic for one complex parameter at a time with the others real by normal families and uniqueness, with bound $C e^{W_P}$. This gives a joint complex box of radii $c_3R_0$ with bound $C'e^{W_P}$. Indeed on rescaling the real box to $[-1,1]^4$, each variable admits a common ellipse of radius $\sigma>1$. The tensor Chebyshev coefficients are bounded by $16Ce^{W_P}\sigma^{-\max n_i}$ by deforming only the largest-index coordinate. Their series converges absolutely on the product of ellipses of radius $\sigma^{1/8}$ by geometric summation and represents the original continuous data by orthogonality. For pure $x$ motion use parameters $z_i/2,-z_i/2$ in each pair. In particular displacements by two physical units are exact grid values. This gives a holomorphic function $f(z_1,z_2)$ on a bidisc of radius $c_4 R_0$ with that bound. The construction can start on any subsequence testing an upper limit.

**Vertical sides and interpolation.** Take $h=c_4 R_0/4$ and $b_1=h/(K J_P)$ for a sufficiently large absolute $K$. If $b_1$ is below a sufficiently large fixed bound including all support offsets and $8d_1$, use the constant estimate. Otherwise on the four products of vertical sides
$$
           \Re z_i=\pm b_1,\qquad |\Im z_i|\le h
$$
we have $|f|\le C$ independent of $P$. In the straight $x$ reading the four patterns of this slot now have mutual projected separation at least $b_1/2$. Indeed the two moved patterns are each separated from their own second-row mate, and the two center groups are still separated by order $R_0$. Therefore each of the four patterns is covered by the axial letter estimate of [the pair proof §2](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound) with the internal gaps fixed. The remaining slots have the norm bounds just proved. Use Hölder with the free complex gaps to obtain a uniform normalized bound. This continuation agrees with $f$ on the overlap. More explicitly the axial interpolation is holomorphic jointly in $z_1,z_2$ throughout neighborhoods of these products of sides, with the same bound there by positive real gaps. Its values on even-tick pure spatial displacements converge on the real overlap, so subsequential normal limits agree with $f$ by applying one-variable uniqueness twice.

Apply the rectangle bound first in $z_2$ with $z_1$ on a vertical side and then in $z_1$ with $|z_2|\le b_1/2$. In each rectangle $|\Re z|\le b_1$, $|\Im z|\le h$ the boundary log modulus above a suitable constant is nonpositive on the vertical sides and at most $C+W_P$ on the horizontal ones. A harmonic majorant of this excess is
$$
      \sqrt2(C+W_P)\cos(\pi\Re z/(4b_1))
                 \frac{\cosh(\pi\Im z/(4b_1))}
                      {\cosh(\pi h/(4b_1))}.
$$
On the disc $|z|\le b_1/2$ this is uniformly bounded by the choice of $J_P,K$. Enlarge the fixed constant before the second application. Cauchy's derivative estimate in $z_1$ on discs along the difference steps, and integration of that derivative over $d_1$ intervals of length two, now cost $C b_1^{-d_1}$. The signs of the steps may be reversed. Summing the fixed number of terms proves (12).

For a fixed tuple, at distance in $[r,r+1)$ there are at most $C(1+r)^{3k-1}$ possible partners. Since $d_1>3k$, summing (12) gives (10). This uses only a finite sum before the mesh upper limit at fixed $P$. One may use all possible pairs of each class, even if the successful class changes with the mesh. A fixed enlargement of the final constant absorbs the upper-limit tolerance.

## 5. From the second moment to thermal probability

Let $K'_j$ be the Gram matrix retaining just the primed entries of (9). It satisfies $0\preceq K'_j\preceq K_j$. Put $X_j=\operatorname{tr}K'_j$. Then $\mathbb E_p X_j\ge cN$ and $\mathbb E_p X_j^2\le C N^2$. For the second inequality use Cauchy–Schwarz on the diagonal sum and the constant bound in (11)–(12) at coincident tuples. Thus $X_j\ge cN/2$ with probability at least $c^2/(4C)$. By (10) and Markov's inequality one can simultaneously impose $\operatorname{tr}K_j^2\le C' N J_P^{3k}$ retaining at least half this probability. On these columns
$$
       \operatorname{rank}K'_j
          \ge X_j^2/\operatorname{tr}K_j^2
          \ge c'N/J_P^{3k}.
$$
There are at most $C P^3$ momentum labels in the primed range per source. Rank counts only terminal rows seen by at least one vector, proving (2).

When the asserted absolute-energy tail holds, take one such source with $E_j\le E_*+(b-a)/2$ on each sufficiently late successful cube. These terminal states have energy below $E_*+b$. At a linear energy threshold strictly between $2(E_*+b)$ and $g$, apply the [finite invariant comparison](WILSON_INVARIANT_MULTIPLICITY.md#1-a-finite-symmetry-estimate) as in [the pair proof §6](WILSON_PAIR_MULTIPLICITY.md#6-the-genuine-finite-wilson-multiplicity-comparison). For the heat version, each integer-tick twisted trace is nonnegative by positivity of the kernel, hence a single momentum trace is bounded by the translation-invariant trace and the latter by $384 z_{\rm inv}(s)$. This proves (3).

## 6. Limits of the result

The interval in (2) consists of signed energy differences. A claim about absolute invariant counts requires control of the source energies as in (3). No estimate of the total number of labels $L^3$ was used. The auxiliary diagonal comparison needs only $W$ rather than an axial pressure bound for a list of boxes. Nevertheless (1) does not give a useful unconditional uniform upper bound as the mesh is removed. The passage to the selected low-energy signal uses the accepted construction inputs cited in [the rank proof](WILSON_SHIFT_INFRARED.md), without a new verification of that construction.

The checks below test the period changes, grid alignment with both parities, pressure and Schatten exponents, Gram truncation, and the harmonic majorant. They do not estimate the actual Wilson pressure or physical mass. In particular this implication does not assert a positive loss for the deterministic [ray update](WILSON_SHIFT_RAYS.md).

~~~sh
python3 -B -W error scripts/check_wilson_ray_infrared.py | diff -u data/wilson_ray_infrared.json -
~~~
