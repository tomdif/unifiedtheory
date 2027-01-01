# A local spectral test at the thermal length

[Wilson overview](WILSON_MASS_GAP_PROGRESS.md) · [Pressure comparison](WILSON_PRESSURE_DYNAMICS.md) · [Finite checks](scripts/wilson_local_pressure.py) · [Lean](UnifiedTheory/Audit/WilsonLocalPressure.lean)

The [paired reflection argument](WILSON_REFLECTED_INCREMENT.md) applies the same spatial estimates to a conditional information increment.

Consider ordinary isotropic four-dimensional $SU(2)$ Wilson cubes, $D$ ticks per physical unit and $s=PD\in4\mathbb N$ ticks per side. Use the [one-reference bound A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md), uniformly on the actual coefficients. Rectangles compared at a fixed mesh and reference side always have that same coefficient. Take mesh limits first and then the physical side $P$ to infinity. Use the common extraction of [the pressure comparison, §1](WILSON_PRESSURE_DYNAMICS.md), on which the log thermal trace $Y_P(t)$ in Perron units, divided by spatial volume $P^3$, tends to $t p_1(t)$ at each fixed clock used below. Here $p_1$ is the excess pressure per four-volume with one finite period. We use the diagonal Wilson transfer and interpolation inputs specified in §2.

## 1. Result

Fix $w\ge1$. At each sufficiently large integer $q$ allow **any** real reading $|F|\le1$ of the links at positive times through $wq$ in a spatial box of radius $wq$. It can depend on the mesh, reference and clock, and can use links between cuts. Use the reflected measure of [D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md), with time reflection $\theta$ at zero,
$$
 c_F(t)=\mathbb E[(\theta F)\tau_t F]=\int e^{-tE}\,d\nu_F(E).
$$
This is a positive measure of mass at most one on **signed** differences of transfer energies in physical units. Write $\sigma$ for $q$ rounded to the even grid, and set $B=2^{-4}(1-\tau_\sigma)^4 F$. Then
$$
 \boxed{\displaystyle
 \limsup_{P\to\infty}\limsup_{D\to\infty}\sup_F
       |c_B(q)|^2 \le C_w q^4 p_1(2q).}                           \tag{1}
$$
Clocks in finite-mesh pairings are on the grid, with rounding tending to zero. In particular for $0<u<v<\infty$,
$$
 b(q)=\limsup_P\limsup_D\sup_F \nu_F([u/q,v/q]),
 \qquad b(q)^2\le C_{w,u,v}\,q^4 p_1(2q).                       \tag{2}
$$
Indeed shifting the two copies before expansion in the transfer basis gives
$$
 c_B(q)=\int e^{-qE}\left(\frac{1-e^{-\sigma E}}{2}\right)^8d\nu_F(E).
$$
On the indicated band the multiplier is eventually at least $e^{-2v}((1-e^{-u/2})/2)^8$. Contributions from negative differences also have the right sign.

The power four in (1) comes from three spatial dimensions and one thermal clock. There is **no logarithmic loss in the spacing** of the readings. The argument below is a conditional analytic proof. The finite checks cover only stated parts of it.

## 2. A complex translation bound in the chessboard seminorm

First work on an exact cube of $n=mL$ ticks, $m$ even, $L$ even, $4\mid n$. Write $d=L/D$ and $P'=n/D$. Keep $m$ fixed through mesh extraction. Allow $d$ to approach a fixed large value, denoted by $d$ in limiting expressions. Use probability normalization for
$$
 N_{m,L}(A)=\left(\mathbb E_{n}\prod_\alpha \Theta_\alpha A\right)^{1/m^4}.
$$
Here one mark in the interior of a cell of side $L$ is copied into every cell by reflections in the walls, conjugating on odd parity. Link reversals are included. The expression under the root is nonnegative. Indeed in any direction it is a normalized trace of a positive power of $JJ^*$ for a marked row transfer $J$. The trace Hölder bound [D35](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md) on the $m$ full rows in each successive direction gives
$$
 \left|\mathbb E_n\prod_\alpha\Theta_\alpha A_\alpha\right|
                    \le\prod_\alpha N_{m,L}(A_\alpha).             \tag{3}
$$
Expanding the diagonal pairing on a sum proves the triangle inequality. Reflections within the original cell preserve the seminorm by translation of the repeated array and conjugation.

Place the center of $F$ within $.001d$ of $(.1,.2,.3,.4)d$ in coordinates $(t,x,y,z)$, permuting axes so the physical translation is along $y$. Suppose the support radius is at most $\epsilon d$ for a sufficiently small absolute $\epsilon>0$. There is an absolute $\rho>0$ such that along further mesh extraction the translates of $F$ extend as vectors $F(z)$ to $|z|\le \rho d$ in the completed limiting seminorm, and
$$
                  N(F(z))\le
       \exp\!\left(C(1+(P')^3)/m^4\right).                       \tag{4}
$$
The exponent tends to zero at fixed cell scale as $P'$ grows. We give the construction, since a bound for simultaneous real translations of all the marks would give no Cauchy estimate for a difference at one mark.

### Existence of the vector

Use a countable dense list of small real shifts, including all shifts required in the application, rounded to even ticks. Extract the finitely many slot pairings for each finite sublist by a diagonal subsequence. The limit of (3) gives a seminorm on the complex span, and the form extends continuously to the completion of its quotient by null vectors. It is conjugate linear on odd slots.

For $A=\sum_a b_a \tau_{u_a} F$ drop the denominator, at least one in bulk units, and shorten all four periods by the power sum inequality of [D34, §3](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/chess.md). This bounds $N_{m,L}(A)$ by the sixteenth root of the **bulk-normalized integral** of the sixteen reflected copies on the $2L$ cube. Apply [K905](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_pulses.md) to this last integral with the shifts independent, reversing the direction at the reflected $y$ centers. Its limiting analytic bound is $\exp(Cd^4)$ on disks of radius $2r d$ for some absolute $r>0$. The geometric margins in K906 allow $\epsilon d$ for the support by taking $\epsilon$ sufficiently small. The reference pressure controls the rectangles used there. Shrink the real list to $|u|<rd/2$. Expanding in all sixteen variables gives
$$
 N\left(\sum_a b_a F(u_a)\right)
       \le e^{Cd^4}\left\|\sum_a b_a e(u_a)\right\|_{\ell^1},
 \qquad e(u)_k=(u/(rd))^k,\quad k\ge0.                          \tag{5}
$$
In an odd slot the coefficient sum is conjugated, with the same absolute value for these real shifts. The $e(u)$ span a dense subspace of $\ell^1$ since their annihilator consists of bounded sequences defining a power series zero on an interval. Thus $e(u)\mapsto F(u)$ extends to a bounded linear map. Its value on $e(z)$ is the desired analytic vector on $|z|<rd$. This first bound provides existence only.

### A sharper norm from the full cube

Return to the original $mL$ cube. Give each of the sixteen vectors of cell parities its own real shift in the original cell frame, used in every cell of that type. The resulting scalar pairing extends jointly on disks $|z_j|\le \rho d$ with bound $\exp(C(1+(P')^3))$, independently of the number of repeats. Here are details of the extension.

* Modulo $2L$ the centers are the sixteen signed choices of the four coordinates. Use the auxiliary translations of K906 for one parity type at a time. Move all copies with the specified signs in $t,y$ by $ad(t+y)$, then those also having the specified $x$ sign by $bd(x+y)$, finally the specified type by $cd(y+z)+ed(y-z)$. The other types' allowed real offsets are as in K906. Along each diagonal the height pattern on the circle of $2L$ ticks is repeated $m/2$ times on the circle of $mL$ ticks. At a given height all transverse copies in the moving group move together. The stationary groups and the moving group therefore have the same separation margins as in K906, including after the first two groups have been split. In particular the final isolation margin before the last two motions is at least $.0005d$ up to small real offsets. Use even height walls and a seam outside the moving blocks.
* In each of the four one-variable continuations vary the gaps just before and after **each** moving block by opposite amounts. Their real parts stay positive, the real free time is at least $n/4$ diagonal steps, and the sum of all gap changes is zero. Blocks can contain arbitrarily many marks since the product has modulus at most one. By [K893–894](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_locality.md) trace Hölder with the unitary closing shift costs at most $(\operatorname{Tr} T_+^{n/4})^2$ in bulk units. Dropping the shift in the ordinary reading bounds this trace by an ordinary rectangular integral of comparable sides. Its logarithm is $O((P')^3)$ by [D58](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/tiles.md) and pressure monotonicity from a smaller cube. The trace cost is paid once for the entire diagonal circle.
* K907 and the subsequent interpolation in K905 use only the four one-variable estimates, their fixed dimensionless intervals, and the number **sixteen** of final parameters. Their estimates apply with this new common majorant. This gives the asserted holomorphic extension along further extraction. The physical spacing may be used as the fixed limiting length in the rescaling of K905. There is no continuation in a growing number of independent variables in this step.

By uniqueness on a dense real product this scalar function equals the completed pairing with vectors $F(z_j)$ in even slots and $F(\overline{z_j})$ in odd slots. This prescription makes the pairing holomorphic. Now take $z_j=z$ on even types and $z_j=\bar z$ on odd types. The result is exactly $N(F(z))^{m^4}$ by continuity. Taking the root proves (4), shrinking $\rho$ if needed.

For $4\sigma\le \rho d/2$, integrate the fourth derivative on a box of four side lengths $\sigma$. Cauchy's estimate on disks of radius $\rho d/2$ gives
$$
 \limsup_D N_{m,L}(B)
  \le \frac{4!}{16}\left(\frac{2q}{\rho d}\right)^4
       \exp(C(1+(P')^3)/m^4).                                   \tag{6}
$$
The argument applies along every subsequence by further extraction, including to marks chosen to approach a supremum. It also works with a negative step and any reflected orientation. Real marks $B$ always have $N_{m,L}(B)\le1$.

## 3. Products on one spatial layer

Choose $d_0=A_w q$ with a sufficiently large fixed $A_w$ and a truncation $R=2^J$. Take
$$
 m=2R\lceil P/(2R d_0)\rceil,\qquad L=256\lfloor s/(256m)\rfloor .
$$
Then $P'=mL/D\to P$ at fixed $P$, and $P/m\to d_0$ in the next limit at fixed $R$. Use the centers of consecutive base cells of side $L$ in a spatial half-box of $m/2$ cells on each side and a single common time row. There are $M=(m/2)^3$ centers. Translate the grid so its time centers are at zero. Use translations of $\theta B$ there, denoted $B_i^-$. Distances $d_{ij}$ are periodic maximum distances of spatial base-cell indices in units of cells, hence agree with ordinary maximum distances on the chosen half-box.

For a nonempty subset $S$ and $i\in S$ take $r_i$ to be the largest power of two at most
$\min(R,\min_{j\in S\setminus\{i\}}d_{ij})$, with the empty minimum infinite. We claim
$$
 \limsup_D\left|\mathbb E_s\prod_{i\in S} B_i^-\right|
 \le \prod_{i\in S} C r_i^{-\beta},
 \qquad \beta=4(31/32)^4>3.                                     \tag{7}
$$
Here $P$ is sufficiently large at fixed $q,J$. Constants in (7) are independent of these three parameters.

**Subdivision.** Choose the origin of a nested dyadic grid by shifting it by whole base cells, independently modulo $R$ on each axis. At the coarsest scale use (3) with cells of $RL$ ticks. To see that this is valid on the actual $s$ cube, place the half-box away from the seam, with at least $2R$ spare cells on both sides in each direction. This is possible for large $P$. Start the coarse array at a translated wall in this spare region and put the excess $s-mL$ at its seam. No occupied coarse row is split. On each successive axis apply D35 to the occupied coarse rows with exponent $m/R$. Their number $k$ is strictly less than $m/R$. The gap trace has clock
$$
  (s-kRL)/(1-kR/m)=mL+(s-mL)/(1-kR/m).
$$
This clock, $mL$ and $s$ differ by bounded numbers of ticks at fixed $P,m,R$. The convexity and reference argument in D35 bounds each log normalization difference by $o_D(1)$. Thus after four directions the cost is $\exp(o_D(1))$ times the product of the occupied coarse cell seminorms on the exact $mL$ cube.

On that cube subdivide a repeated parent of side $rL$ into sixteen children. Apply (3) to the entire child grid. Each original child occurs $(m/r)^4$ times up to reflections, which preserve the child norm. Taking the parent root leaves one power of each child norm. Blank cells cost one. The cell of side $r_i L$ containing $i$ has no other center from $S$, since base-cell indices in it differ by at most $r_i-1$ in each direction. All supports lie inside their base cells. These singleton cells are disjoint by nesting, so refinement can stop at each of them.

**Moving the mark inside a cell.** If its center is at least $r_iL/64$ from all walls, the distinct center coordinates in the repeated singleton pattern are separated by at least $r_i L/32$ on each axis. Apply the row bound D35 to intervals of length $L'=r_iL/128$ with exponent $m'=128m/r_i$. Place the centers at the prescribed fractions of these shorter intervals, up to grid rounding. There is room since the intervals are disjoint, and $L'$ is even. At every step the unused time is exactly $(m'-k)L'$ for $k$ occupied rows, so all unmarked normalization factors cancel. Reflections on processed coordinates leave the other row coordinates unchanged. This bounds the singleton seminorm by a geometric mean of shorter cell seminorms of its reflected marks, with the multiplicities of the original copies. Choose $A_w$ so that the support and shift conditions for (6) hold even for the shortest interval. With $R$ fixed the exponential in (6) is eventually bounded by two for **all** $r_i\le R$ as $P$ grows. Each good center therefore costs at most $C r_i^{-4}$. The trivial bound one holds at all other centers.

For $r_i\ge64$, under the uniform choice of origin the possible offsets in one direction are the $r_i$ half-integers in cell units. At least $31/32$ of them have the required margin. Therefore at least $(31/32)^4$ of the origins are good for that center. Take the geometric mean of the product inequalities over all $R^4$ origins. No independence between centers is used. Absorb $r_i<64$ into the constant. This proves (7).

## 4. Exponential moments and the strip comparison

Give each site a private independent sign channel with conditional mean $B_i^-$. Write its output $U_i\in\{-1,1\}$. Uniformly in deterministic $|y_i|\le1$ and $|t|\le t_0$ for a fixed $t_0>0$ we have
$$
 \limsup_D\sup_y\frac1M\log\mathbb E_s e^{t\sum_i y_i U_i}
              \le C(t^2+|t|R^{-\beta}).                          \tag{8}
$$
Indeed, conditioning on the field gives the product of $\cosh(t y_i)+B_i^-\sinh(t y_i)$. Extracting the coshes costs at most $\exp(Mt^2/2)$. Expand the remaining product over subsets and use (7) and $|\tanh(t y_i)|\le|t|$. At fixed $P,J$ this is a finite expansion with bounds independent of $y$. The remaining sum is at most
$$
 \sum_S a^{|S|}\prod_{i\in S}
       \left(R^{-\beta}+\sum_{j\in S\setminus\{i\}}d_{ij}^{-\beta}\right),
 \qquad a=C2^\beta |t| .
$$
Each site chooses one arrow to a distinct neighbor or the constant term. Connectivity ignores direction and counts the constant as no edge. The row sums of the kernel are at most
$K=\max(1,\sum_{j\ge1}(24j^2+2)j^{-\beta})<\infty$.
Singleton components have total weight $MaR^{-\beta}$. For size $k\ge2$, label the vertices and allow at most $k^k$ choices of arrows or constants. For each connected choice keep one spanning tree, dropping other factors at most one. Sum over positions from the leaves inwards, allowing coincidences away from tree edges. This gives $MK^{k-1}$ per labelled choice. Dividing by $k!$ counts each labelled realization on distinct sites with the correct weight. Since $k^k/k!\le e^k$ the total weight at size $k$ is at most $M(eKa)^k$. Exponentiating the sum of connected weights allows overlapping components and bounds the whole nonnegative sum above. For $eKa\le1/2$ the terms of size at least two contribute at most $2M(eKa)^2$ to the logarithm. This proves (8).

Use the right readings $Y_i=\tau_q B_i$ at the same spatial sites. At large $P$ the two collections fit in disjoint strips with gaps of length $q$ on **both** sides by enlarging the strips into the unused part of the circle. The information in nats between $U$ and $Y$ satisfies, by data processing and [D26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md),
$$
 I(U;Y)\le \left(2+\frac{2q}{P-2q}\right)Y_P(2q).
$$
Use the actual grid clocks in this formula. Under the product of marginals condition on $Y=y$ and apply (8). Under the joint law the expected dot product is $M c_B(q)$ by translation invariance. The entropy variational inequality therefore gives for $0<t\le t_0$
$$
 t |c_B(q)|\le M^{-1} I(U;Y)+ C(t^2+t R^{-\beta})+o_D(1).
$$
The absolute value is allowed by using both signs of $t$. This argument uses the **ordinary** strip information. It does not apply (8) to signs conditioned on an exterior cut.

Since $P^3/M\to 8d_0^3$, the ordered upper limit of the information term per site is at most $32 d_0^3 q p_1(2q)$. Send $J$ to infinity only now. The left side is independent of the observation grid. For $x=\limsup_P\limsup_D\sup_F|c_B(q)|\in[0,1]$ we obtain
$$
                    tx\le 32 A_w^3 q^4 p_1(2q)+Ct^2 .
$$
Taking $t=\min(t_0,1/(2C))x$ when $x>0$ proves (1).

## 5. Consequences for the pressure test

Since $p_1$ decreases,
$$
 \sum_{j\ge0} b(2^j q_0)^2
       \le \frac{4 C_{w,u,v}}{15}
                     \int_{q_0}^\infty t^3 p_1(t)\,dt .          \tag{9}
$$
Indeed the integral on $[q,2q]$ is at least $15q^4p_1(2q)/4$. Thus the integrability hypothesis in [the pressure comparison](WILSON_PRESSURE_DYNAMICS.md) excludes even a nonsquare-summable dyadic sequence of signals at energy of order $1/q$ and spatial and temporal size of order $q$. A weight bounded below at every large such clock forces at least logarithmic divergence of the pressure integral. The weaker $p_1(t)=o(t^{-4})$ already implies $b(q)\to0$.

For a fixed band $[u,v]$ the same calculation, retaining the exact exponential in the mesh limit, bounds its weight by $C_{w,u} e^{qv}q^2\sqrt{p_1(2q)}$. Thus a bound $p_1(t)\le C e^{-\mu t}$ would exclude every fixed positive band below $\mu$ in the limiting reflected spectral measures. Passing to a field theory also requires the approximation, spectral convergence and density hypotheses of [D257](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md). Equations (1)–(9) supply **lower** pressure bounds from signals. Even decay of the scaled weight to zero permits spectral support down to zero with diminishing weight. A positive spectral threshold has not been proved.
