# Moving one local reading away from all the others on a Wilson torus

30 December 2026 (New York) · Proof for review · [Trace and translations](WILSON_CLOCK_DIFFERENCES.md) · [Layer averages](WILSON_LAYER_CONCENTRATION.md) · [Application to the two steps](WILSON_SEAM_FLUCTUATIONS.md) · [Checks](scripts/check_wilson_separated_insertions.py) · [Record](data/wilson_separated_insertions.json) · [Lean](UnifiedTheory/Audit/WilsonSeparatedInsertions.lean)

## 1. What the estimate controls

Use a periodic isotropic four-dimensional $SU(2)$ Wilson integral, including all sectors. We use either time $N$ with three spatial periods $2N$, or the actual even reference cube of side $n_0$ with $N\le n_0\le C_{\rm ref}N$. Take $128\mid N$. Use the [ordinary and diagonal transfer identities](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) and the [short central pressure input](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size) at this coefficient. Constants may depend on the fixed reference index. In particular changing a diagonal closing shift to the unshifted trace costs a bounded partition ratio. The proof below specifies the sizes used.

Write $\tau_s$ for the time translation by $s$ lattice ticks. Choose fixed positive exponents
$$
   a,\ h,\ v,\ u,\ r,\qquad
   v-a-h\ge .002,\quad u-2a-v\ge .002,\quad r-a-u\ge .002,
                      \qquad r<1 .                                \tag{1}
$$
Let $p$ be the largest even number at most $N^a$, and $q=200000p$. At most $p$ real readings are placed on the torus. Each is a gauge-invariant bounded function of links within distance $O(N^h)$ of a given center, with sup norm at most $N^2$. Distances of centers use the maximum of the four circular coordinate distances in the **original periods**.

Suppose the distinguished center has distance at least $N^r$ from each other center. Replace its reading $F$ by
$$
       P F=\sum_s c_s\tau_s F,\qquad
       \sum_s |c_s|\le N,\quad |s|\le C N^h,\quad
       \sum_s c_s s^j=0\quad(0\le j<q).                           \tag{2}
$$
Then, for all sufficiently large $N$,
$$
       \boxed{\displaystyle
       \left|\mathbb E\left[(P F)\prod_{i\ne *}F_i\right]\right|
                                      \le N^{-20p}.}               \tag{3}
$$
The empty product is allowed. This bound works with arbitrary coincidences among the other marks. Different neighbors can obstruct all of the coordinate clocks through the distinguished point. The proof first translates **groups** in space, then translates smaller groups in space and time, and finally estimates (2) using the ordinary time clock alone.

The earlier [parity displacement construction K906](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_pulses.md#2-successively-isolating-one-mark) motivates this order. Here the points are arbitrary, their number grows, and interpolation is on the integer grid. No limiting analyticity of the field is required.

## 2. A clock with two free gaps

We will use ordinary shifts along an axis, and diagonal shifts along $e_t+e_j$ for spatial $j$. For the diagonal the height $t+x_j$ is taken modulo the time period. A unit diagonal step advances height by two. In the short rectangle the perpendicular period in the plane is $2N(e_t-e_j)$ and there are $N/2$ diagonal steps with a closing translation. On the reference cube the analogous numbers are $n_0$ and $n_0/2$. Removing the closing shift and then reading in the ordinary time axis and dropping its translation bounds the numerator by the ordinary rectangle with plane sides $N/2,4N$ or $n_0/2,2n_0$ respectively. The four-volume is unchanged. The pressure hypothesis bounds that rectangle in bulk units and the ordinary starting partition in those units is at least one.

Suppose some readings move together and the remaining readings stay fixed. In the chosen projected height the moving group lies in one interval, separated on **both** sides by empty intervals of length at least $D$ from every stationary mark, including supports. Lift the blocks across a seam if necessary. Put the closing translation on one of the free gaps. Its phase in the transfer basis is fixed throughout integer displacements. The usual block representation, with heights padded to even walls for a diagonal, has the two gaps of lengths $d,e\ge cD$ in clock steps. Whole-block translation by $j$ changes these to $d+j,e-j$. The normalized integral extends to complex displacement $z$ with
$$
   \left|\frac{\operatorname{Tr}(A T^{d+z} U B T^{e-z})}{Z}\right|
                          \le C\prod_i\|F_i\|_\infty
                          \qquad (|\Re z|\le c' D) .               \tag{4}
$$
Here $T$ is the positive transfer, $U$ is the closing translation (identity in an ordinary clock), and $Z$ is the original partition. For a diagonal use a common system of transverse lifts so the motion is exactly one row translation. We verify (4) in bulk units, subtracting the infinite-volume pressure per site from every strip in proportion to its volume.

Write $l$ for the full number of clock steps and $l_1=\lceil l/2\rceil$. The unshifted $\operatorname{Tr}T^{l_1}$ in bulk units is bounded. In an ordinary clock this follows directly from the short pressure input. For a diagonal the unshifted plane periods are $l_1(e_t+e_j),n_s(e_t-e_j)$ with $n_s=2N$ or $n_0$. First shorten **both** diagonal lengths to $l_1$ for an upper bound on log partition per site. This uses positive transfer in the other diagonal and the power sum inequality as in the [two diagonal readings](WILSON_DIAGONAL_ISOLATION.md#3-a-complex-extension-of-size-proportional-to-the-isolation). Reading the equal-length torus in the ordinary time direction and removing its closing shift gives sides $l_1,2l_1$. All sides are now at least $N/4$. The four-volumes before and after shortening are comparable. This argument also covers an odd $l$ and avoids taking the greatest common divisor of unequal diagonal periods.

In (4) retain every unoccupied gap within $A,B$ as well. Enclose individual marks with bounded padding and merge overlapping strips. The total occupied length is $O(p(N^h+1))=o(N)$ by (1). Within the moving group the internal gaps are unchanged. An occupied strip of width $w$ has operator norm bounded by $\|T\|^w$ times the product of its sup norms, by pointwise kernel domination. Also $\|T\|^{l_1}\le\operatorname{Tr}T^{l_1}$. All real free lengths $d_i$ are positive and their sum $l'\ge l_1$ is unchanged. Trace Hölder at exponents $l'/d_i$ costs $\operatorname{Tr}T^{l'}\le(\operatorname{Tr}T^{l_1})^{l'/l_1}$ for the free powers. The denominator in bulk units is at least one. This proves (4), with a **single** constant independent of the number of marks. The holomorphic powers use zero on the null space, with the [fixed-factor approximation](WILSON_CLOCK_DIFFERENCES.md#2-independent-displacements-in-the-same-trace) on compact subdisks. If the whole array moves, translation invariance makes the integral constant.

## 3. Six translations to separate the time coordinates

Set $R=N^r,\ U=N^u,\ V=N^v$. Use the following elementary choices throughout. In a real interval of length $D$ one can find a gap of width at least $D/(p+1)$ between at most $p$ listed numbers, with interval endpoints included in the partition. To select $q$ integer nodes in $[D,2D]$ one may first remove at most $p$ intervals of radius $cD/p$, with $c=1/100$. If $D/q\to\infty$, a greedy choice still gives $q$ nodes separated by $D/(10q)$, since the initial exclusions and all subsequent discarded neighborhoods together remove fewer than half the available integers for large $N$. A circular exclusion intersects the candidate region in at most one interval here because $D=o(N)$.

Measure the difference of any coordinate as the target position minus the other one. All group choices use the original centers. Use one construction per spatial axis $j=1,2,3$.

1. In the ordinary $x_j$ coordinate, choose a radius in $[R/4,R/2]$ leaving a gap of at least $cR/p$ to every listed absolute distance from the target. Let $A_j$ contain all points inside this radius. A common translation of $A_j$ along $e_j$ by $s_j\in[U,2U]$ is admissible in (4), from zero, since $U=o(R/p)$. Choose $q$ nodes for this motion. Exclude $s_j$ bringing the target within $c U/p$ in height $t+x_j$ of **any** point outside $A_j$. Each such point gives one forbidden interval because the height of the target increases by $s_j$ relative to it. The three choices are independent since the other two straight motions do not affect this height.
2. In height $t+x_j$ the differences within $A_j$ have not changed. Among these points take those at height distance below a radius in $[cU/(4p),cU/(2p)]$ chosen with clearance at least $c' U/p^2$. Call this subgroup $B_j$. It contains the target and is independent of all chosen node values. All points outside $A_j$ miss this smaller interval by the straight-node exclusions. Thus $B_j$ can move as a block along $e_t+e_j$ by $d_j\in[V,2V]$. The two surrounding gaps persist with all earlier diagonal motions in place since their total displacement is $O(V)=o(U/p^2)$. Here and throughout, support widths including the stencil in (2) are negligible relative to these gaps.
3. Choose $q$ nodes for $d_j$ successively, allowing each list to depend on earlier choices. For any other point outside at least one $B_j$, consider the **last** index $j$ for which it is outside. The time difference after this motion is the original time difference plus $\sum_{i\le j:\ {\rm outside}\ B_i} d_i$. Exclude the interval leaving final distance less than $cV/p$ on the time circle. Again there are at most $p$ exclusions at that stage. Later motions preserve that time difference. A point in all $B_j$ has all spatial distances below $R/2$, hence original time distance at least $R$ by hypothesis, unchanged by these motions.

After all six moves the isolated point has free ordinary time gaps of size at least $c''V/p$ since $N^h=o(V/p)$. This remains true across a spatial half-period alias in a diagonal clock. The first group membership always uses distance on the **full spatial circle**.

## 4. Restoring the translations

For $q$ ordered nodes in $[D,2D]$ at separation $D/(10q)$, interpolation to zero has absolute coefficient sum at most
$$
      \sum_{j=1}^q\frac{(20q)^{q-1}}{(j-1)!(q-j)!}\le C_1^q .     \tag{5}
$$
Indeed each denominator is a product of distances to the other nodes. The last inequality follows by the binomial sum and the factorial bound. On a complex disk of radius $d$ with bound $M$, the degree $q-1$ Taylor residual at nodes of magnitude at most $2D<d/2$ is at most $2M(2D/d)^q$. Thus interpolation costs at most $2M(C_2D/d)^q$ in absolute error. This argument only evaluates the function at integer motions and zero.

Expand first over all three straight motions in order, the later motions still zero. Then expand over the three diagonal motions in order, with earlier parameters already fixed at their nodes. Equation (4) applies separately at each stage. This nested expansion allows the last node lists to depend on preceding values. The ratios $D/d$ are at most $C U p/R$ and $C Vp^2/U$ respectively.

At a leaf, apply (4) to the distinguished **undifferenced** mark in the ordinary time clock. In (2) the Taylor polynomial through degree $q-1$ vanishes after summation. The cost uses the ratio $C N^h p/V$. Thus all three ratios are $O(N^{-.002})$. Including all absolute interpolation weights, the six accumulated errors and the terminal bound are together at most
$$
       C N^{2p+1} C_3^{7q}\,(N^{-.002})^q\le N^{-20p}             \tag{6}
$$
for sufficiently large $N$. Here the extra $N$ allows the coefficient sum in (2), also in the intermediate estimates. This proves (3). The very large factor in $q/p$ is only for slack in (6).

## 5. A time average that reproduces polynomials

For the same even $q=2k$ put $I=\{\pm1,\pm3,\ldots,\pm(2k-1)\}$. Write $w_i(x)$ for the Lagrange polynomials at these nodes. For an odd positive integer $D$ and positive integer stride $H$, define
$$
  A F=\frac1D\sum_{|j|\le(D-1)/2}\sum_{i\in I}
          w_i(-j/D)\,\tau_{H(iD+j)}F,\qquad P=1-A .                \tag{7}
$$
For fixed $j$ any polynomial of degree less than $q$ in $H(iD+j)$ is reproduced at $i=-j/D$. Thus $P$ has the cancellations in (2) and support at most $2qDH$ in time.

Write $a_l$ for the coefficients of $A$ at shifts $Hl$. They obey
$$
     \sum_l |a_l|\le C\log(2q),\qquad
     \sum_l |a_l|^2\le C/D,\qquad
     \sum_l |a_l-a_{l-1}|\le C\log(2q)/D .                         \tag{8}
$$
In fact $|w_i(0)|\le 2/|i|$ by the [odd-node formula (10)](WILSON_BOUNDARY_RECORD_GAIN.md#6-a-stencil-for-all-eight-trial-terms). For $|x|\le1/2$,
$$
      w_i(x)=w_i(0)(1+x/i)
               \prod_{j>0,\ j\in I,\ j\ne |i|}(1-x^2/j^2).
$$
Every factor in the product has modulus at most one and the sum of the absolute derivatives is at most $\sum_{j\ge1}j^{-2}$. This bounds $|w_i|+|w_i'|$ by $C/|i|$. Each node uses its own disjoint interval of $D$ consecutive integers. Sum the sup bounds and their squares, then the adjacent changes including the two endpoints of each interval, to get (8). The derivative bound will permit a single first difference in a high moment estimate.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_separated_insertions.py | diff -u data/wilson_separated_insertions.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_separated_insertions.py --lean
~~~

The finite tests check cyclic group separation, the last motion affecting a time difference, polynomial reproduction, the coefficient bounds and the exponent choices. The transfer representation and the analytic estimates require separate review.
