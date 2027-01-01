# Volume growth of the product rank from bounded local signals

26 December 2026 · Proof for review · [Ordinary chessboard estimates](WILSON_LOCAL_PRESSURE.md) · [Exact return](WILSON_SPATIAL_RETURN_PRODUCTS.md) · [Earlier count](WILSON_SYMMETRIC_ENTROPY.md) · [Dyadic power comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md)

## 1. Volume in place of a side

Use the isotropic $SU(2)$ Wilson transfer, the [one-reference pressure assumption](WILSON_LONG_TIME_COLUMNS.md#1-allowing-a-cold-time-direction), positivity for all ordinary transfers and the diagonal transfer and interpolation arguments in [the chessboard proof §2](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm). Use integer $P,M,D$, $s=PD\in4\mathbb N$, $T=MP$ with $1\le M\le P^a$ for any fixed $a$. The mesh limit at fixed $P$ precedes the large-box limit.

Let $|F|\le1$ be real, local of bounded physical radius $w$ in positive time, and set
$$
              G=2^{-8}(1-U_0^2)^8 F                                \tag{1}
$$
using translation by two **physical time** units in the difference. Take all $N=V^n$ ordered tuples of $n$ centers from a grid of $V\asymp_w P^3$ points specified below. In the notation of [the return inequality](WILSON_SPATIAL_RETURN_PRODUCTS.md#1-a-finite-inequality), the following estimate holds for the zero-delay column matrices:
$$
 \boxed{\displaystyle
  \limsup_{D\to\infty} \sum_j p_j\operatorname{tr}\big(K_j(0)^2\big)
                           \ \le\ N(C n)^n\qquad (2\le n\le V).}    \tag{2}
$$
Here $C$ and the grid spacing may depend on the uniform support and reference constants. They are independent of $P,n$ and the readings inside the indicated boxes. Both copies of the same center in the column bound are used. The improvement over [the separate-coordinate argument](WILSON_SIMULTANEOUS_COPIES.md) comes from using the nearest other point in **three spatial dimensions**, via subdivision in four dimensions. The choice of time difference also avoids any zero on positive energies.

## 2. The size of a repeated singleton

Here are the quantitative inputs on the growing range of cells. Write $\mathcal Z$ for the partition function in true bulk units. For all rectangular sides comparable to $P$,
$$
                   0\le\log\mathcal Z\le C P^3                      \tag{3}
$$
for sufficiently large $P$ and fine meshes. This follows directly from [the wall bound (1)](WILSON_UNIFORM_BULK_LIMIT.md#1-a-lattice-inequality-with-no-smallness-hypothesis). At an integer clock of physical size comparable to a large fixed reference, $C_B$ there is bounded by the one-reference assumption. Multiply the pressure difference bound by the volume. Use the argument at the actual coefficient throughout, also for the small auxiliary cubes, without retuning.

Take an exact repeated grid on a four-cube of physical side $P'$ comparable to $P$, with even repeat count $m'$ on each axis and cell side $d=P'/m'$ in physical units. Let $\mathcal N$ be the seminorm defined by taking the $(m')^4$-th root of the normalized product of all its reflected copies. For $d$ above a fixed sufficiently large constant and the mark at the prescribed fractions $(.1,.2,.3,.4)$ of a cell up to $.001$ and permutation, we use
$$
              \limsup_D \mathcal N(G)\le
               C_w d^{-8}\exp\big(C(1+P^3)/(m')^4\big).            \tag{4}
$$
The distinguished translation axis of [the analytic displacement proof K905–909](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_pulses.md) is chosen to be physical time. For (4) use the vector proof of [the chessboard estimate (4)–(6)](WILSON_LOCAL_PRESSURE.md#2-a-complex-translation-bound-in-the-chessboard-seminorm) with its same radius $\rho d$. The Cauchy estimate is now for eight derivatives with step two and factor $2^{-8}$, costing at most $8!(2/(\rho d))^8$ once $16<\rho d/2$. Both signs of the difference, reflections and conjugations are permitted.

For clarity, the first scalar interpolation on the cube of side $2d$ costs $\exp(Cd^4)$, and is used **only** to construct the analytic vector at each fixed geometry. The second interpolation on the full cube moves each of the sixteen parity types together with all its copies. It costs $\exp(C(1+P^3))$ before taking the root, by (3) and the diagonal argument in that proof. The interpolation uses a fixed number of parameters. All ratios used in the isolation of the parity types and all displacements after division by $d$ are fixed. Thus no constant in this second bound increases with $d$ apart from the displayed cost. We will use (4) for $d\le C_w P^{1/6}$, so its exponential is bounded uniformly, since $(1+P^3)/(m')^4=O_w(P^{-1/3})$. There is no diagonal limit with $d$ growing as the mesh is taken. At every $P$ there are finitely many sizes, each fixed in this step.

## 3. Two grids at separated times

Put
$$
   R=2^{\lfloor(\log_2 P)/6\rfloor},\qquad
   m=4R\lceil P/(4RH)\rceil,\qquad
   l=256\lfloor s/(256m)\rfloor ,
$$
with $H$ a fixed large integer depending on the support and the reference. Use $m$ base cells of $l$ ticks on each spatial axis and $Mm$ cells in time, apart from leftover ticks at the seams. The physical spacing $l/D$ tends to $P/m$, which is in $[H/2,H]$ for all large $P$. The cell centers are at integer ticks. Choose the spatial centers from $m/2$ consecutive cells on each axis in the middle of each grid. Thus $V=(m/2)^3$. Each local product uses a common bounded slab with padding. We can group a reflected and an unreflected list at zero delay in a single time row, since $H$ is sufficiently large.

For a given pair of tuples apply [the thermal second moment bound (7)](WILSON_PRODUCT_RANK.md#4-the-squared-matrix-norm). Its upper bound is a product expectation on two time rows, with the same $2n$ spatial centers in both. Separate the rows by exactly $Mm l/2$ ticks by choosing the free time split. This leaves positive gaps in both directions. Shift the grid to keep both rows away from the seam by at least $2R$ base cells. The first row has the $2n$ markers $G$ or its time reflection and the other row has their reflected copies. Bounded physical offsets from the reference time within a row do not matter. The reference center of each mark in its base cell is the row center. Coincident centers are allowed.

For each of the $2n$ spatial centers, let $r_i$ be the largest power of two at most
$$
              \min\{R,\ \max(1,\min_{h\ne i}
                       \|q_i-q_h\|_\infty)\},
$$
where $q_i$ gives its spatial cell indices. We claim that the mesh upper limit of the absolute product expectation is at most
$$
              \prod_{i=1}^{2n} C r_i^{-2\beta},\qquad
                        \beta=8(31/32)^4>7.                       \tag{5}
$$
The two time rows are counted separately. Here are the details of using [the subdivision proof §3](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer) for this geometry.

* Use a nested dyadic grid with a common origin chosen uniformly modulo $R$ base cells in each of the four axes. At the coarsest scale the array of rows in each direction leaves unoccupied intervals. Put the leftover ticks there. Apply [the row inequality D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md#2-reflect-entire-occupied-rows-before-shortening-periods) in all four directions, with even exponents $m/R$ in space and $Mm/R$ in time. As in that proof the differences of the log normalizations tend to zero, since the clocks compared differ by a bounded number of ticks at each fixed $P,M,m,R$ and each log on the surrounding interval is bounded there. In time the leftover $M(s-ml)$ is also bounded at each such fixed geometry. There are finitely many marked cells, so these errors disappear before summing.
* On the exact rectangle of lengths $(Mm l,m l,m l,m l)$ subdivide any repeated parent into sixteen children, using the four-axis chessboard inequality. Reflections preserve each child seminorm. The number of its copies in the repeated parent equals the root order of the parent, leaving one power for each child. A cell of side $r_i l$ with $r_i>1$ containing center $i$ is a singleton, since indices in a cell differ by at most $r_i-1$ and the other row is farther away. Stop there if no earlier stop was made. For $r_i=1$ use bound one on the corresponding base cell, including any product at a coincidence. The indicated singleton cells are disjoint by nesting.
* For a repeated singleton of side $r_i l$, shorten **only time** to length $m l$ using the power sum inequality on the repeated pattern. In the notation $J$ for a time row of thickness $r_i l$, the raw bulk-normalized trace with $Mm/r_i$ copies is $\operatorname{Tr}[(JJ^*)^{Mm/(2r_i)}]$. It is at most $\big(\operatorname{Tr}[(JJ^*)^{m/(2r_i)}]\big)^M$. Drop the original denominator, at least one, before shortening. Taking the parent root leaves the cube seminorm times at most $\exp(C P^3/(m/r_i)^4)$ by (3), uniformly bounded as in (4). This avoids a large factor proportional to $M$ in the log cost per singleton.
* If the center is at distance at least $r_i l/64$ from all four pairs of walls, apply the row bound to subintervals of length $r_i l/128$ with even exponent $128m/r_i$. Repeated centers in any one axis are separated by at least $r_i l/32$ when distinct. The shorter intervals can thus put each center at the prescribed coordinate for (4) up to grid rounding. The unused time in each direction is exactly the number of unused intervals times their length, so all gap normalizations cancel. The original reflected pattern becomes bounded by a geometric mean of the shorter repeated seminorms, using [the singleton placement in §3](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer). By (4) its cost after shortening is at most $C r_i^{-8}$. Choose $H$ large enough even for the shortest cells. For other origins use the trivial bound one on the original normalized singleton.
* For $r_i\ge64$, in each axis the center is uniformly distributed on the half-integer offsets of that cell. The fraction satisfying the margin in that axis is at least $31/32$. The four offsets are independent for this one center. Take the geometric mean over all origins of the bounds for the same expectation. Each copy then costs at most $C r_i^{-\beta}$, with $r_i<64$ absorbed into $C$. No independence between different centers is needed. There are two copies of each center. This proves (5).

## 4. A forest with singletons

For each of the $2n$ indices use an arrow to a nearest other index with a fixed tie rule when the distance is below $R$, and choose a constant otherwise. After enlarging $C^{2n}$ in (5), an arrow to $h$ costs $(1+\|q_i-q_h\|_\infty)^{-2\beta}$ and a constant costs $\eta=R^{-2\beta}$. A connected component of this graph has a unique terminal constant or a unique directed cycle. Drop one factor from each cycle using a prescribed deletion. This assigns each tuple to a single rooted forest. The remaining product is bounded using just that forest. In a forest with $c$ components at least $(2c-2n)_+$ roots are singletons. Each singleton carries $\eta$, since it cannot arise from a cycle. Other root penalties can be discarded.

For fixed roots and parents, sum out the leaves with cost at most
$\sum_{q\in\mathbb Z^3}(1+\|q\|_\infty)^{-2\beta}<\infty$ per edge. The roots cost $V^c$. There are at most $\binom{2n}{c}(2n)^{2n-c}$ root and parent assignments, including an overcount. Apart from factors $C^{2n}$ the sum for this $c$ is bounded by
$$
           n^{2n-c} V^c\eta^{(2c-2n)_+}
             \ \le\ (nV)^n.                                      \tag{6}
$$
For $c\le n$ use $n\le V$. For $c>n$ use $V\eta^2=V R^{-4\beta}=o(1)$ since $V=O(P^3)$ and $4\beta/6>3$. The sum over $c$ is absorbed by the constant to the power $n$. Since the trace of the square sums over precisely these ordered $2n$ centers, (6) proves (2).

All uses of analytic interpolation have a fixed number of parameters, coming from the parity types. The increase in $n$ enters the forest bound and the finite chessboard products. The estimate is conditional on the indicated analytic inputs and supplies no upper bound on the number of Wilson states.
