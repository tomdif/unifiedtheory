# A spatial tail bound in individual thermal columns

26 December 2026 · Proof for review · [Thermal columns](WILSON_THERMAL_COLUMNS.md) · [Momentum bound](WILSON_MOMENTUM_UPPER.md) · [Finite tests](scripts/wilson_momentum_parallelogram.py) · [Record](data/wilson_momentum_parallelogram.json) · [Lean algebra](UnifiedTheory/Audit/WilsonMomentumParallelogram.lean)

## 1. The statement

A weak limit of spatial momentum measures can hide systematic holes in the list of finite-volume momenta. For example uniform weight on every other momentum cell has the same weak limit as uniform weight on all cells. We prove a tightness estimate on Fourier coefficients that rules out this effect for certain local Wilson readings, even when one first squares **inside each column** of the transfer matrix. There is no assumption here that the Perron column carries appreciable thermal probability.

Use the ordinary isotropic $SU(2)$ Wilson law on the periodic four-cube of $s=PD$ ticks per side, with $P$ an integer tending to infinity and $D$ ticks per physical unit tending to infinity first, $s\in4\mathbb N$. Keep the coefficient of this cube throughout each comparison. Assume the [one-reference pressure bound A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) as in [the momentum estimate (1)](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes). All upper limits below have this order. Sections 3 and 4 state precisely where the hypothesis enters.

Let $F$ be a cutoff-dependent cylinder of modulus at most one in a fixed physical box on the positive-time side. Write $U_a$ for translation by one physical unit along axis $a$, with 0 denoting time. Use the reading
$$
            G=\prod_{a=1}^3\big((1-U_a)/2\big)^7 F .
$$
It too has modulus at most one. Take a common slab of $w$ ticks with interior padding for the reading. The width $w/D$ stays bounded. Write $A$ for its insertion including the two half weights, $K$ for the positive time transfer in Perron units, and $z(h)=\operatorname{Tr}K^h$. Use a simultaneous eigenbasis of $K$ and spatial translations, with positive eigenvalues $\lambda_j$, spatial momentum labels $m_j\in(\mathbb Z/s)^3$, and thermal weights $p_j=\lambda_j^s/z(s)$. Pad by free ticks at both ends to kill any transfer null space. Degeneracies are allowed. For delay $t\ge0$ in ticks, $t/D$ bounded, put
$$
 \begin{aligned}
 E_{ij}&=D\log(\lambda_j/\lambda_i),\qquad d=2w+t,\qquad H=s/2-d,\\
 w_{jq}(t)&=\sum_{i:\,m_i-m_j=q\bmod P}
        |A_{ij}|^2\lambda_j^{-2w}e^{-(t/D)E_{ij}},\\
 r_j(t,x)&=\sum_{q\in(\mathbb Z/P)^3}e^{2\pi i q\cdot x/P} w_{jq}(t).
 \end{aligned}                                                       \tag{1}
$$
The signed energies have both signs. Throughout $|x|$ is the maximum of the three shortest circle distances to zero. Let $\mathbb E_p$ denote averaging over the initial state $j$.

**Theorem.** Uniformly for these readings at fixed support and delay bounds,
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\limsup_{P\to\infty}\limsup_{D\to\infty}
          \sum_{|x|>N}\mathbb E_p |r_j(t,x)|^2=0 .}                    \tag{2}
$$
In particular $P^3\mathbb E_p\sum_q w_{jq}(t)^2$ stays bounded. The content beyond boundedness is that only a fixed number of low Fourier modes are needed to approximate the individual profiles in mean square, to any fixed accuracy. This is a statement about the spatial distribution on the mesh of size $2\pi/P$. It does not bound the bottom of the spectrum.

## 2. Why there is a parallelogram

Use $T_x$ for spatial translation by $Dx$ ticks acting on the transfer space, and define
$$
 B_x=A^* K^t T_x A T_x^*,\qquad
 \overline B_x=P^{-3}\sum_y T_y B_x T_y^* .
$$
The bar in this expression denotes a spatial average. The diagonal of either matrix is $\lambda_j^d r_j(t,x)$. Keeping this diagonal in a sum of squares as in [the column bound (2)](WILSON_THERMAL_COLUMNS.md#2-which-states-can-contribute) gives
$$
 \begin{aligned}
 \mathbb E_p |r_j(t,x)|^2
 &\le z(s)^{-1}\operatorname{Tr}(\overline B_x^* K^H\overline B_x K^H)
   =P^{-3}\sum_y C(x,y),\\
 C(x,y)&=z(s)^{-1}\operatorname{Tr}( B_x^* K^H T_y B_x T_y^* K^H).
 \end{aligned}                                                       \tag{3}
$$
The equality uses translation invariance. Every $C$ is an ordinary expectation of four bounded local marks with spatial centers $0,x,y,x+y$, the first two in an early slab and the last two in a late slab half a period away. Each is a translate of $G$ or its time reflection with conjugation. In particular $|C|\le1$ without a transfer normalization cost.

Let $|u|_P$ denote one-dimensional circle distance. Define
$$
 R_a=\min\{|x_a|_P,|y_a|_P,\max(|x_a-y_a|_P,|x_a+y_a|_P)\},
                   \qquad R=\max_{a=1,2,3} R_a.
$$
For a given axis the two possible nearest-neighbor distances among the four marks are the minima of $|x_a|_P,|y_a|_P$ and one of the two diagonal distances. Their maximum is $R_a$. Thus when $R$ is large one mark is isolated along one spatial axis. For $0\le r\le P/2$ integer we have
$$
 P^{-3}\#\{(x,y):R\le r\}
 \le P^{-3}\big[2P(2r+1)+2(2r+1)^2\big]^3
 \le 12^3(r+1)^3 .                                                   \tag{4}
$$
Indeed in one coordinate either $x$ or $y$ is small, or both $x-y$ and $x+y$ are small. The last linear map has at most two preimages. This counts the configurations near half a period as well. The bound extends to larger $r$ by the trivial count.

## 3. An isolated mark

Choose a fixed integer $W\ge10$ large enough to contain the supports about their indicated centers in each spatial direction within radius $WD$, including the shifts in the differences, and with time widths $d\le WD$. For $R\ge256W$ we show
$$
 |C(x,y)|\le 7!\left(\frac{3}{2R}\right)^7
        \exp\left(\frac{8\Delta}{RD}\right),\qquad
        \Delta=\log z(s/2)-\log z(s).                                \tag{5}
$$
The assertion is for sufficiently fine meshes at each $P$. In this section it suffices that $\Delta=o(D)$ there. This follows from A6 by separate monotonicity of the pressure, since the log partition over bulk at $(s/2,s,s,s)$ is bounded at fixed large $P$ and dominates $\log z(s/2)$ by the spatial Perron bound. To see the latter, the spatial Perron log per site is the limit of the log per site as time tends to infinity and is at least the infinite-volume pressure. When the meshes are divisible by the cell counts below, the exponential loss can be omitted exactly.

Expand **only** the seventh difference along the isolating axis of the isolated mark. Use that axis as transfer time. For the undifferenced mark interpolate translation by $z$ ticks, changing the two adjacent free gaps by $+z,-z$ via spectral powers of this positive transfer. Call the normalized expectation $f(z)$. The same $K,z(h)$ apply by symmetry. The two free gaps can accommodate $|\Re z|\le\lfloor RD/2\rfloor$ with strictly positive real parts. At fixed regulator this is a bounded analytic strip function, continuous on its edges. Indeed the real powers give trace-class bounds there and the imaginary powers are contractions on the support. All other marks may be grouped into a complementary slab. At integer $z$ this is the ordinary translated expectation.

Here is a uniform bound on either vertical edge. Let $m$ be the least even integer at least $3P/R$, so $m\le4P/R$. Arrange $m$ cells of $\ell=\lfloor s/m\rfloor$ ticks and a remainder $h=s-m\ell<m$ around the circle. At the real shift on the edge, rotate this grid so each mark, with one tick of padding, lies within some cell. The fraction of forbidden starts is at most
$$
       4\big(m(2WD+4)+h\big)/s<1 .
$$
The isolated mark is alone in its cell since $\ell\le RD/3$ and it is still separated by at least $RD/2$ in center distance. The imaginary factors can be moved to the two ends of that cell by commutation through the free gaps. Regrouping the ordinary factors there is legitimate by the original path integral factorization. A cell operator $J$ with bounded marks has kernel dominated in modulus by $K^\ell$ in the full slice representation. Thus
$$
 \|J\|_m^m=\operatorname{Tr}(J J^*)^{m/2}\le z(m\ell)
$$
by integrating the even cycle in absolute value. This is also the argument of [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md). Hölder for the $m$ cells, the imaginary contractions and the unmarked remainder gives
$$
       |f(z)|\le z(s-h)/z(s)\le\exp(2h\Delta/s)
                             \le\exp(8\Delta/(RD)).
$$
The middle inequality uses log convexity and $h\le s/2$. The strip maximum principle extends the estimate to the interior. Cauchy's estimate with radius $RD/3$ at each point of $[0,7D]$ and the integral formula for the seventh difference of step $D$, divided by $2^7$, prove (5).

On dyadic shells (4) and (5) give, for $N\ge256W$,
$$
      \limsup_{\rm ordered} P^{-3}\sum_{R>N}|C(x,y)|\le C_0 N^{-4}.    \tag{6}
$$
This part alone gives the boundedness assertion after including $R\le256W$. It leaves configurations with bounded $R$ but arbitrarily large $|x|$.

## 4. The invariant sigma field of bounded local limits

We record how little mixing is required. Along any ordered subsequence consider countably many bounded local readings with uniformly bounded physical support for each, together with all their integer translations and coordinate reflections. Extract a joint limiting probability law by compactness on the countable product of bounded closed disks. One can first extract at fixed $P$ and then as $P$ tends to infinity. Equivalently in a diagonal argument choose $D$ large enough at each $P$ for any finite list of bounds used there, exhausting the lists. The law is translation and reflection invariant, and obeys reflection positivity for local products supported in an open half-space. This follows from the same property on the cubes. Polynomial cylinder functions in the readings and their conjugates are dense in $L^2$. Include the underlying $F$ and its images in this construction.

For coordinate $a$ write $R_a$ temporarily for reflection through zero acting **without** conjugation on functions. In this section only it denotes a unitary, unrelated to the distances of §2. Let $\Pi_a$ be conditional expectation on the sigma field invariant under $U_a$. Then
$$
 U_a^n\longrightarrow\Pi_a \text{ weakly as } n\to+\infty,\qquad
 R_a\Pi_a=\Pi_a,\qquad \Pi_a=\Pi_b\quad\text{for all }a,b.              \tag{7}
$$

For the first assertion take a bounded local $L$ on the positive side. The sequence $\langle R_a L,U_a^n L\rangle$ is real, bounded and convex for $n\ge0$. On a finite ring this is the sum of nonnegative weights times real exponentials of signed energy differences, as long as the insertions fit. The inequalities pass to the limit. A bounded convex sequence on the half-line converges. Polarization gives convergence for any two such readings. Translating arbitrary local readings into the required halves changes the integer separation by a fixed amount. Density and unitarity give weak convergence, and the mean ergodic theorem identifies the limit. For the second assertion approximate any invariant $h$ in $L^2$ by a cylinder and translate that cylinder far enough into the positive side. Its distance to $h$ is unchanged. Reflection positivity gives $\langle R_a h,h\rangle\ge0$. As $R_a$ is an involution preserving the invariant space, its negative eigenspace there is zero.

For the third assertion use [the momentum estimate (1)](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes) along axis $a$ as time. Let $a\ne b$, let $|L|\le1$ be real on the positive side, and take fixed $n\ge1$, $0<v<k$. In the finite spectral integral for $\langle R_a L,U_a^n(1-U_b)L\rangle$ the multiplier is $e^{-nE}(1-e^{ip_b})$, up to a choice of sign for momentum. For $|p_b|<k$ the absolute integral is at most $k$ by the reflected bound at delay $n$. For $E>v$ it is at most $2e^{-nv}$ by the bound at delay zero. On the rest, Cauchy-Schwarz costs twice the square root of the product of the reflected bound at $2n$ and the zero-delay mass on $E\le v,\ |p_b|\ge k$. The latter mass tends to zero by the momentum estimate under A6. Thus in the limiting law
$$
 |\langle R_a L,U_a^n(1-U_b)L\rangle|\le k+2e^{-nv}.
$$
Send $n$ to infinity and then $k$ to zero with $v=k/2$. As $U_b$ commutes with $\Pi_a$, this gives $\|(1-U_b)\Pi_a L\|^2=0$ by taking real parts. Translation into the half-space, linearity and density prove $\operatorname{ran}\Pi_a\subset\operatorname{ran}\Pi_b$. Interchange the axes. This proves (7). The use of the momentum estimate only requires the vanishing of those fixed off-cone masses. A common invariant sigma field can instead be assumed directly in applications where it is available by other means.

Write $\Pi$ for this common projection. There is conditional positivity for any bounded local $L$ on the positive side of $a$,
$$
                  \Pi\big(\overline{R_a L}\, L\big)\ge0.              \tag{8}
$$
Indeed approximate the indicator of any invariant event by cylinders translated into that side as above. Apply reflection positivity to their products with $L$ and use $R_a\Pi=\Pi$ in the $L^2$ limit. The resulting integral against each invariant event is real and nonnegative, proving (8). In particular, if $|L|\le1$ and $\Pi L=0$,
$$
 \left\|\Pi\big(\overline{R_a U_a^r L}\,U_a^r L\big)\right\|_2^2
 \le \mathbb E\big[\overline{R_a U_a^r L}\,U_a^r L\big]
 =\langle R_a L,U_a^{2r}L\rangle\ \longrightarrow 0.                 \tag{9}
$$
All reflected, conjugated and translated versions of $G$ have $\Pi G=0$ by the spatial differences. The argument allows a nontrivial invariant sigma field.

## 5. Two pairs separated along one axis

Fix $M$. We prove
$$
 \lim_{N\to\infty}\limsup_{\rm ordered}
       \sup_{\substack{R\le M\\ |x|>N}} |C(x,y)|=0.                  \tag{10}
$$
Suppose along a subsequence $|x_a|_P\to\infty$ with $R\le M$ for one spatial axis $a$. If $|y_a|_P\le M$, group $0,y$ and $x,x+y$. Otherwise $|x_a-y_a|_P,|x_a+y_a|_P\le M$ and group $0,x+y$ and $x,y$. In either case in the $a$ direction there are two clusters of bounded width with both intervening gaps tending to infinity in physical units. Each cluster has one early and one late mark. The other spatial coordinates may be anywhere.

Here is the useful operation on two far-apart slabs. Enclose them in intervals of equal width $lD$ for a fixed sufficiently large integer $l$, with insertion operators $J_1,J_2$. If the gaps are $u,v$ in ticks, $u+v=s-2lD$, then
$$
 \frac{|\operatorname{Tr}J_1 K^u J_2 K^v|}{z(s)}
 \le\sqrt{Q_{J_1}(u)\,Q_{J_2^*}(u)},\qquad
 Q_J(u)=\frac{\operatorname{Tr}J K^u J^* K^v}{z(s)} .                 \tag{11}
$$
This is Hilbert-Schmidt Cauchy-Schwarz. At fixed total gap, $Q_J$ is convex by its nonnegative spectral expansion. If both gaps are at least $2rD$, bound each factor by the maximum at the two endpoints $2rD,s-2lD-2rD$. Each endpoint describes a slab paired with its own conjugate reflection across the middle of the shorter gap. The orientation may be reversed. Thus one can replace a diverging separation by an arbitrary large fixed **even** separation in an upper bound. Only the slab and its own reflection survive.

Apply (11) first along $a$ with any fixed positive integer $r$. Each resulting expectation now has two time groups half a period apart. Within either group there is just one original mark and its own conjugate spatial reflection. All its spectator coordinates agree with those of its reflected copy. Translate the spatial reflection plane to zero. The group, after centering its other coordinates, has the form
$$
                L_r=\overline{R_a U_a^r L}\, U_a^r L
$$
for one of the possible original marks $L$ in a bounded box on the positive side. Here we use the reflection notation of §4. Anchor the slabs at the mark centers with integer physical padding, increasing $l$ if necessary. The bounded offsets in direction $a$ are integers, so after extraction the choice of $L$ can be held fixed as $r$ varies. A reversal of orientation is absorbed by reflection and conjugation. Any internal tick offsets in time, including those of $t$ and $w$, may be retained in the underlying bounded readings.

Next apply (11) along **time** to these two time groups, with a fixed positive integer $T$ in place of $r$. After this operation all coordinates of the four marks lie in a bounded box for each fixed $r,T$. Any unbounded transverse translation between the early and late groups has disappeared. Each endpoint expectation is the ordinary reflected expectation of one group at separation $2T$, after changing its time origin and possibly its orientation. Neither change affects the norm of its invariant projection.

Extract as in §4 for all the finitely many slab choices and countably many $r,T$. The operations give upper bounds by the maximum over the finitely many endpoint choices. In the limiting law, first let $T\to\infty$ at fixed $r$. By (7) the time pairings tend to $\|\Pi L_r\|_2^2$. Now let $r\to\infty$. By (9) these all tend to zero. This rules out every subsequence with a positive lower bound in (10). In particular, the argument also deals with the two centers near a half-period that would be missed by treating only $|y_a|_P\le M$.

## 6. Conclusion

Sum (3) over $|x|>N$. The part $R>M$ costs at most $C_0 M^{-4}$ in upper limit. For fixed $M$ the rest costs at most $12^3(M+1)^3$ times the supremum in (10), by (4). Send $N$ to infinity first and then $M$ to infinity. This proves (2). Parseval with the convention in (1) gives the stated mean-square bound. The proof only needs a difference order larger than three for (6).

The [finite tests](scripts/wilson_momentum_parallelogram.py) check the circle geometry including even periods, the diagonal and spatial averaging in (3), and both gap choices of (11). The [Lean checks](UnifiedTheory/Audit/WilsonMomentumParallelogram.lean) concern finite inequalities. The compactness argument, pressure hypothesis and passage to a continuum field are separate.

