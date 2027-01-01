# A surface-order exponential moment for Wilson boundary data

[Direct pressure comparison](WILSON_MEAN_DIRECT.md) · [Marked cells](WILSON_HOLONOMY_TAILS.md#3-upper-density-and-the-marked-integral) · [Dirichlet integrals](WILSON_BOX_SIGNALS.md#4-lower-density) · [Full box records](WILSON_DENSE_BOXES.md)

## 1. Result and conventions

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson
law on side $n\ge b$ with probability Haar on the positive links and
density proportional to $\exp(-bS)$. The price $S$ sums
$d(U_f)=1-\operatorname{Re} U_f=\tfrac12|1-U_f|^2$ over elementary
squares once each, using unit quaternions. Write $Z(t)$ for the
partition function at coefficient $t$. All vector norms on the
lattice use counting measure.

Fix any translated copy of the closed lattice box $Q=[0,L]^4$.
Throughout, $L$ is a sufficiently large integer and
$$
                  2 L^{12}\le b,\qquad \kappa=L^9/\sqrt b .
$$
Write $H$ for the price in $Q$ including the boundary squares,
$W$ for the links in its boundary, and
$$
               B(W)=\min_{U|_{\partial Q}=W} H(U).
$$
This is continuous in the boundary data by compactness. Then
$$
 \boxed{\displaystyle
       \mathbb E_b e^{bB(W)/4}\le e^{C L^3},\qquad
       \mathbb P_b\{b B(W)>C_0 L^3+u\}\le e^{-c L^3-u/4}
                   \quad (u\ge0).}                                \tag{1}
$$
The constants are absolute. These statements hold separately for
every specified box with no divisibility of $n$ by $L$.

For each fixed $K$ and every $W$ with $b B(W)\le K L^4$, §3
gives a conditional Gaussian chart with log likelihood error
$O_K(\kappa+e^{-cL^4})$ on a ball of radius a sufficiently large
constant times $L^2$. The omitted conditional probability is at
most $e^{-cL^4}$. In particular the log error is $O_K(1/L)$ when
$2L^{20}\le b$, which includes $L=\lfloor(b/2)^{1/29}\rfloor$.
It tends to zero for $L\to\infty$ with $L=o(b^{1/18})$.
The wider range $2L^{12}\le b$ in (1) only needs an error of
order $L^3$ in the log integrals.

The conditional linear field has a deterministic curl shift $r$.
Sections 5–6 give a surface-order tail for $\|r\|^2$ and a
deterministic way to reproduce its effect on a central core by
translating a standard Gaussian input. For a core of side $2s$
with the padding of §6 the squared translation cost is at most
$C(s+1)^4/L$ outside a set of probability $e^{-cL^3}$.
The argument uses only the finite Wilson integral.

## 2. A tree estimate with a square-root loss

A link is interior if its three coordinates transverse to its
direction are strictly interior. These are precisely the edges
having at least one strictly interior endpoint. Choose a boundary
spanning tree, then a forest of interior edges rooting every
strictly interior vertex at one boundary vertex and never connecting
two boundary vertices. Their union is a tree. Use a tree for which
every root path is a concatenation of a bounded number of
coordinatewise monotone paths. Constants involving the tree may
depend on this fixed bound. The example below needs just one.

For example root at the origin. At a nonzero boundary vertex with
a zero coordinate, decrease a nonzero coordinate by one. At a
boundary vertex without a zero coordinate, preserve a coordinate
equal to $L$ and decrease another positive coordinate. Each path
to the origin stays on the boundary. Interior vertices can simply
descend in the fourth direction. To include a prescribed interior
coordinate box as a subtree, use descending paths inside the core
to its lower corner, reducing coordinates in a fixed order. From
that corner and all other interior vertices outside the core
descend in the fourth direction, switching to the core rule on
entering it. Choose all parents deterministically. Every step to
the root decreases the coordinate sum and the core tree is
contained in the forest.

In the gauge where the combined tree is identity, and for additive
edge arrays $x$ zero on the same tree, we have
$$
 \max_e |U_e-1|\le C\sqrt L\,\|(1-U_f)_f\|_2,\qquad
 \max_e |x_e|\le C\sqrt L\,\|dx\|_2 .                              \tag{2}
$$
Here $dx$ is the signed sum around each elementary square. In
either case close the edge by the two tree paths. The resulting
word has length $O(L)$ and has at most $C(k+1)$ vertex occurrences
within sup distance $k$ of any point. Indeed on a monotone segment
the coordinate variations between the first and last such visits
sum to at most $8k$.

To bound this loop, take a uniformly random vertex $p$ of $Q$
and contract the loop using the successive maps
$$
        H_k(x)=\left\lfloor (1-k/L)x+(k/L)p\right\rfloor,
                        \qquad 0\le k\le L ,
$$
with coordinatewise flooring. The image of a link is a link or
a point, and successive images of a vertex differ by at most one
per coordinate. Join successive vertex images by fixed coordinate
paths. Each swept edge gives a closed word of length at most ten,
in a coordinate rectangle of bounded diameter. It can be filled
there by at most a constant number of elementary squares. To see
this, sort the signed steps by coordinate, preserving order within
each coordinate. The paths stay in the coordinate hull and each
interchange uses one square. The sorted loop cancels.

The original loop chord is bounded by the sum of all filling
chords with multiplicities. Indeed for one step compare the two
loops after transporting the new base point to the old one.
Consecutive joining paths cancel, and the product triangle
inequality gives the sum of the swept word chords. Conjugation
does not change a chord. The last loop is constant. The same
argument works for the norm of the additive circulation.

For step $k$ to $k+1$ let $m_k(f)$ be the expected number of
uses of $f$. Then
$$
      \sum_f m_k(f)\le CL,\qquad
      \sup_f m_k(f)\le C(1+k)^{-3}.
$$
For a hit, the image $H_k(x)$ of the starting vertex of the
edge must be within bounded distance of $f$. Its initial position
$x$ must therefore be within $k+C$ of $f$, leaving $O(1+k)$
occurrences. For each occurrence the probability is at most
$C(1+k)^{-4}$, since for $k>0$ each of the four independent
coordinates of $p$ is restricted to an interval of length
$O(L/k)$, and for $k=0$ we use one. Thus
$\sum_{k=0}^{L-1}\|m_k\|_2\le C\sqrt L\sum_{k\ge0}(1+k)^{-3/2}$.
Averaging the chord inequality and using Cauchy–Schwarz proves
(2).

## 3. The uniform chart and the conditional integral

Every square meeting an interior link lies in $Q$. Consequently
conditioning on all links other than the interior ones gives
the law with normalizer
$$
              Z_W(t)=\int e^{-tH}\,dU_{\rm int}
$$
at coefficient $t$. The boundary prices are included on both
sides of this normalization. Gauge the boundary tree to identity
first, extending the change by identity at interior vertices.
It leaves $B$, $Z_W(t)$ and all plaquette prices unchanged.
Use the forest to set its edges to identity with boundary fixed.
For any values of the forest variables the remaining links have
only been translated on the left and right. The action of the
transformed links is independent of the forest variables, whose
product Haar integral is one. Equivalently the rotations at
strictly interior vertices that undo the forest gauge are
independent Haar, by triangular changes along the forest, also
independent of the gauge-fixed field.

There remain
$$
       d_L=4L(L-1)^3-(L-1)^4=(3L+1)(L-1)^3
$$
free links. Use three-color imaginary logarithms with the scaling
$U_e=\exp(x_e/\sqrt b)$, zero on the tree. Let $D$ map the free
coordinates, extended by zero on the forest and boundary, to
their additive curl, including all three colors. By (2) it is
injective. Its range $\mathcal D$ consists of all curls of edge
arrays with zero boundary. Indeed an additive gradient from a
vertex array zero on the boundary can set the forest entries to
zero one by one without changing a curl. With the scaled boundary
logs fixed, the curl of the full array has the form
$$
                 dx=z+r,\qquad z\in\mathcal D,\quad
                 r\perp\mathcal D .                              \tag{3}
$$
The shift $r$ is the perpendicular projection of the curl of the
boundary logs extended by zero. Let $x_*$ be the unique tree-zero
array with those boundary values and curl $r$, and $Y(z)$ the
unique zero-boundary, forest-zero primitive of $z$. Thus
$x=x_*+Y(z)$. The uniqueness follows from injectivity.

Put
$$
 G_L(t)=(2\pi^2)^{-d_L}t^{-3d_L/2}
                  \int_{\mathbb R^{3d_L}}e^{-\|DX\|^2/2}\,dX .
$$
This is the zero-boundary Gaussian factor. We use one fixed
choice of tree at both temperatures. The integral is unchanged
by a different choice of forest, since changing additive tree
gauges has unit absolute Jacobian on the free edge coordinates.
Indeed both the map and its inverse have integer entries on a
single color by path summation. For $b/2\le t\le b$,
$$
      G_L(t)\ge e^{-CL^4}t^{-3d_L/2},\qquad
      Z_W(t/2)\le e^{CL^4}t^{-3d_L/2}.                            \tag{4}
$$
For the first estimate integrate on a product of unit balls.
For the second use [the Dirichlet integration bound (6)](WILSON_BOX_SIGNALS.md#4-lower-density).
In the vertical forest keep one crossing square for each free
transverse link down to the preceding level and one top-strip
square for each remaining vertical link towards the first
coordinate wall. Drop the other prices. Integrate the latter
links in decreasing first coordinate, then the transverse ones
in decreasing height. Each integral is bounded by $Ct^{-3/2}$.
Only variable squares are used, so the upper bound applies also
when fixed square prices are given weight $1/8$.

### Uniform estimates on the chart

For any fixed $J$, if $bH\le J L^4$, (2) and the principal angle
bound by a constant times the chord show that all scaled logs
satisfy $\|x\|_\infty\le C_J L^{5/2}$. Conversely that log bound
holds if a tree-zero additive array has $\|dx\|\le J L^2$.
Throughout such a log bound the principal exponential charts are
injective for large $L$ and expansion of the four factors gives
$$
       \|(\sqrt b(U_f-1))_f-dx\|_2
          \le C_J L^2 L^5/\sqrt b=C_J L^7/\sqrt b .
$$
The additive vector is embedded in the imaginary coordinates.
Each quadratic remainder is bounded by a constant times the sum
of the four squared log lengths divided by $\sqrt b$. The
factor $L^2$ is from the number of squares. The right side is
$O_J(L)$ under our size assumption. If either $bH\le J L^4$
or $\|dx\|\le J L^2$, both norms being compared are $O_J(L^2)$
and
$$
       \left|bH-\tfrac12\|dx\|^2\right|\le C_J\kappa .             \tag{5}
$$
The same absolute bound holds with any weights in $[0,1]$ on
the individual squares in both expressions. The extra log of
the product of Haar sinc factors is at most $C_J L^9/b$ in
absolute value, since the Haar element per free link is
$(2\pi^2)^{-1}b^{-3/2}(\sin u/u)^2\,d^3 x_e$ with
$u=|x_e|/\sqrt b$.

### Integral and likelihood at a given boundary

Suppose $bB(W)\le K L^4$ for fixed $K$. A minimizer in tree
gauge supplies the small boundary logs and gives
$\|r\|\le C_K L^2$ by (3) and (5). The choice $z=0$ in (3)
also lies in the chart by (2). Applying (5) to the minimizer
and to this trial, respectively, proves
$$
            |bB(W)-\tfrac12\|r\|^2|\le C_K\kappa .                \tag{6}
$$

For $b/2\le t\le b$ one has
$$
 \boxed{\displaystyle
   \log Z_W(t)=\log G_L(t)-\frac{t}{2b}\|r\|^2
                         +O_K(\kappa+e^{-cL^4}).}                 \tag{7}
$$
In detail, for a sufficiently large fixed $D_0$ consider the
ball $\|z\|\le D_0 L^2$ in (3). All its arrays have
$\|dx\|\le (D_0+C_K)L^2$. By (5) its unnormalized measure in
$z$ is
$$
       G_L(t)e^{-t\|r\|^2/(2b)}
       \exp\big(O_{K,D_0}(\kappa)\big)\,d\gamma_{b/t}(z),
$$
where $\gamma_v$ is centered Gaussian of covariance $vI$ on
$\mathcal D$. This follows by the affine change of free coordinates
with linear part $D$, since $r\perp\mathcal D$. The factor
$b^{-3d_L/2}$ from the scaled logs combines with the Gaussian
rescaling to give $t^{-3d_L/2}$. The Gaussian outside the ball
has mass at most $e^{-cL^4}$ for sufficiently large $D_0$ by
the exponential moment of $\|z\|^2/8$ and $3d_L\le9L^4$.

To check the actual omitted integral, choose $J$ sufficiently
large depending on $K$, then $D_0$ large enough that
$bH\le J L^4$ implies $\|z\|\le D_0 L^2$ in the principal chart.
Outside this chart ball the integral is at most
$e^{-J L^4/4} Z_W(t/2)$. By (4) and $\|r\|\le C_K L^2$ its
ratio to $G_L(t)e^{-t\|r\|^2/(2b)}$ is at most $e^{-cL^4}$.
This proves (7) and the conditional mass bound since
$\kappa=O(L^3)$. The constants may depend on a fixed larger
choice of $D_0$ as well.

In particular at coefficient $b$, the actual conditional
probability measure restricted to the chart ball, with no
renormalization there, is
$$
   \mathbf 1_{\{\|z\|\le D_0 L^2\}}\,
            \exp\big(O_{K,D_0}(\kappa+e^{-cL^4})\big)\,d\gamma_1(z).
                                                                    \tag{8}
$$
The error between the two log densities here is pointwise.
No bound on the conditioning probability of a particular $W$
is needed.

## 4. Pressure at two temperatures

We need the leading coefficient in the marked-cell bound with
an error of surface order. Specifically, with $V=n^4$ and
$\ell=\lfloor(b/2)^{1/12}\rfloor$,
$$
              V^{-1}\log[Z(b/2)/Z(b)]
                         =\tfrac92\log 2+O(1/\ell).               \tag{9}
$$
For the smaller scale $\ell=\lfloor(b/2)^{1/29}\rfloor$ this
already follows from [the shared-wall estimate (12)](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls).
Here are the changes and counts for the larger scale.

Use the same packing of $N=\lfloor n/\ell\rfloor^4$ closed
boxes of side $\ell$, separated by shared walls or by the
remainder strips. Freeze the complement of their interior links.
Within a box let $\Psi$ be $H$ with fixed square prices multiplied
by $1/8$. For $t=b/2,b$ one has
$$
  \int e^{-t\Psi}\,dU_{\rm int}\le e^{C\ell^3}G_\ell(t)
                   \quad\text{for every boundary}.               \tag{10}
$$
Indeed on $t\Psi\le J\ell^4$ one has $bH\le16J\ell^4$.
Use the vertical forest and the monotone boundary tree. Apply
the weighted chart estimate (5) with $\kappa_\ell\le\ell^3$,
drop the nonnegative fixed-face quadratic terms, and enlarge
the free integration to the full Euclidean space. The columns
of $D$ vanish on the dropped rows, so completing the square
costs at most the same $G_\ell(t)$. The omitted integral is at
most $e^{-J\ell^4/2} e^{C\ell^4}t^{-3d_\ell/2}$ by (4) applied
to $\Psi$. Choose $J$ large using the lower bound there for
$G_\ell(t)$. The argument applies also when the low-price set
is empty.

Conversely when all boundary link angles in the given frame
are at most $t^{-1/2}$,
$$
  \int e^{-tH}\,dU_{\rm int}\ge e^{-C\ell^3}G_\ell(t).             \tag{11}
$$
Gauge just the forest. Extend the boundary logs, scaled here
by $\sqrt t$, by zero, giving a curl $r_0$ with
$\|r_0\|^2\le C\ell^3$. In the free zero-boundary variables
restrict to $\|DX\|\le6\ell^2$. By (2) the free logs scaled by
$\sqrt t$ are $O(\ell^{5/2})$ and the boundary logs are at
most one. The estimates of (5) and the Haar correction apply
with error $O(\ell^3)$ directly to their sum since $t\ge\ell^{12}$.
The Gaussian ball has mass at least one half by the second
moment bound for $3d_\ell$ coordinates. Averaging $X$ and
$-X$ in the integral bounds the exponential of the cross term
with $r_0$ from below in the average by one. This proves (11).

Each variable square occurs in just one box. A fixed square
occurs in at most four, so after (10) at least half its price
is still available. For the upper bound use the
[disjoint wall pieces](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls).
For each of four choices of the wall coordinate, fix that
coordinate to a packing interval's lower endpoint and take
the $\ell-1$ strict interior vertices of a packing interval
in each other coordinate. There are $4N$ disjoint pieces.
Within each three-dimensional piece keep crossing faces
in one chosen direction with coefficient $t/2$. Conditional
on the links of that direction, integrate the transverse
links along the open chains from the top down, one factor
$C t^{-3/2}$ for each step. The total step count is
$J_0=8N(\ell-2)^2(\ell-1)$. Thus
$$
            Z(t)\le G_\ell(t)^N e^{CV/\ell}t^{-3J_0/2}.
$$

For the lower bound gauge a spanning tree of the fixed links
to identity, with the other links also transformed. The fixed
graph is connected, since a vertex outside the strictly interior
sets has a coordinate outside all open packing intervals.
Holding it fixed, move the other coordinates to zero, then
move it to zero. There are $V-N(\ell-1)^4$ such vertices and
$4V-4N\ell(\ell-1)^3$ fixed links. After this tree gauge the
number of remaining fixed links is
$d_\partial=3V+1-Nd_\ell=O(V/\ell)$.
Restrict them to angles at most $t^{-1/2}$, paying at most
$e^{CV/\ell}t^{3d_\partial/2}$ in reciprocal volume. All
fixed-only square prices times $t$ are bounded on these caps
and their number is $O(V/\ell)$ by incidence. Apply (11) in
every box, allowing repeated fixed squares to be charged.
This yields
$$
            Z(t)\ge G_\ell(t)^N e^{-CV/\ell}t^{-3d_\partial/2}.
$$
The counts give
$$
 d_\partial-J_0=3(V-N\ell^4)+1+
                   N(34\ell^2-64\ell+33)=O(V/\ell^2),
$$
since $V-N\ell^4=O(V\ell/n)$ and $n\ge b$. As
$\log b=O(\ell)$ the discrepancy costs $O(V/\ell)$ in the
log. Subtract the two pressure comparisons, using
$Nd_\ell+d_\partial=3V+1$ and the exact power of $t$ in
$G_\ell(t)$. This proves (9).

## 5. Marking and cancellation

Mark every unit four-cell containing any square of $Q$, with
each such cell marked once. There are at most $(L+2)^4$ of
them, since each lower coordinate ranges from $-1$ to $L$
in box coordinates. Give the cell the multiplier
$$
                \exp\left(\frac b8\sum_{f\subset\mathrm{cell}}
                                                   d(U_f)\right).
$$
Every square of $Q$ occurs in four marked cells, and no square
anywhere occurs more than four times. The product dominates
$e^{bH/2}$. The [positive strip argument](WILSON_HOLONOMY_TAILS.md#3-upper-density-and-the-marked-integral)
gives
$$
  \log\mathbb E_b e^{bH/2}
       \le (L+2)^4 V^{-1}\log[Z(b/2)/Z(b)]
       \le \tfrac32 d_L\log 2+C L^3.                              \tag{12}
$$
For the first step, in any direction a one-tick strip has
identical modified static multipliers on its two ends because
each cell contributes the same tangential pattern on both.
All crossing coefficients are nonnegative. The crossing
operator is the product of positive single-link kernels
$\exp(c u\cdot v)$ up to constants, composed with the commuting
gauge projection. Positivity follows by the tensor power series.
Thus the strip with its two static multipliers is positive.
Schatten Hölder bounds the trace of the strip product by the
geometric mean of the traces with each strip repeated $n$
times. Repetition in the four directions gives fully marked
and unmarked tori, with weight of full marking equal to the
marked fraction. The second step in (12) uses (9),
$L\le\ell$ and $d_L=3L^4+O(L^3)$.

Condition on the complement of the interior links. The exact
conditional expectation of $e^{bH/2}$ is $Z_W(b/2)/Z_W(b)$.
We claim for every boundary
$$
       \log \frac{Z_W(b/2)}{Z_W(b)}
           \ge \tfrac32 d_L\log 2+\tfrac14 bB(W)-C L^3.           \tag{13}
$$
For $bB(W)\le100L^4$ subtract (7) at the two temperatures.
The result is $\tfrac32 d_L\log 2+\|r\|^2/4+O(\kappa+e^{-cL^4})$.
Use (6) and $\kappa\le L^3$ to obtain (13). For
$bB(W)>100L^4$, the ratio is at least $e^{bB(W)/2}$
pointwise by the minimum, and $bB(W)/4$ exceeds
$\tfrac32 d_L\log2$. This proves (13) in both cases.

Exponentiating (13) and averaging, the entire leading
volume factor cancels against (12). This proves the first
assertion of (1). Markov's inequality with $C_0$ sufficiently
large gives the stated probability bound.
In particular, except on a set of probability at most
$e^{-cL^3}$, the chart of §3 applies with $K=100$ and
$$
                           \|r\|^2\le C L^3                       \tag{14}
$$
by (6). The estimate includes the fixed-face part of the
shift. All comparisons are at the original Wilson law.

## 6. Harmonicity and a localized Gaussian translation

The following estimates are deterministic for the affine
decomposition (3). In the central region one has
$$
       \sup_{f\subset [L/4,3L/4]^4}|r_f|
                               \le C L^{-2}\|r\|_2.                \tag{15}
$$
Indeed $dr=0$ on three-cubes since $r=dx_*$. Also $d^*r=0$
on all interior edges by orthogonality to the curls of
zero-boundary arrays. On faces away from the boundary, the
sum $d^*d+dd^*$ is the ordinary positive lattice Laplacian
on each component of a face array indexed by its starting
vertex. To check this, write $d=\sum_i e_i\wedge D_i$ using
forward differences. The adjoint uses contractions and
$D_i^*$. Differences and adjoints commute in the interior
and contraction in direction $j$ anticommutes with exterior
multiplication by $e_i$ up to $\delta_{ij}I$. Thus only
$\sum_i D_i^*D_i$ remains. Each scalar component of $r$
is harmonic there.

Here are elementary details of the interior estimate in
dimension four. If $u$ is scalar harmonic and $\phi$ a real
cutoff supported strictly within its harmonic region, summation
by parts against $\phi^2 u$ gives
$$
       \sum_{xy}|D(\phi u)_{xy}|^2
                    =\sum_{xy}|\phi(x)-\phi(y)|^2u(x)u(y).
$$
On two nested interior cubes separated by a fixed positive
multiple of $L$, take a cutoff equal to one on the smaller
and zero before the boundary of the larger, with slopes
$C/L$. The gradient norm on the smaller cube is therefore
at most $C/L$ times the function norm on the larger one.
Forward differences remain harmonic with one layer of margin
removed. Iterate on four nested steps between the cubes
$[L/8,7L/8]^4$ and $[L/5,4L/5]^4$, reserving at least two
extra layers at each step for large $L$. For every subset
$I\subset\{1,2,3,4\}$ the mixed difference
$D_I=\prod_{i\in I}D_i$ then satisfies
$$
        \|D_I u\|_{2,[L/5,4L/5]^4}\le C L^{-|I|}\|u\|_2 .
$$
On an interval of $m$ vertices, evaluation at any one point
is the mean plus a sum of first differences with coefficients
of magnitude at most one, by telescoping to all the other
points and averaging. Tensor the four evaluation formulas
on the latter cube. For the term using differences in $I$,
the coefficient array has norm at most $C L^{|I|-2}$
since $m$ is comparable to $L$ in each direction. Apply
Cauchy–Schwarz to every term and use the mixed difference
estimates. This gives $|u(x)|\le C L^{-2}\|u\|_2$ on the
central cube and proves (15).

Suppose now that the chosen forest contains a spanning tree
of a core $Q_s=o+[-s,s]^4$, $s\ge1$ integral, and
$Q_{2s+2}\subset[L/4,3L/4]^4$. There is a vector
$v\in\mathcal D$ with
$$
      \boxed{\displaystyle
      Y(v)|_{Q_s}=x_*|_{Q_s},\qquad
      \|v\|_2^2\le C(s+1)^4 L^{-4}\|r\|_2^2 .}                    \tag{16}
$$
The equality concerns every link of the core in the indicated
forest frame.

To construct it, subtract from $x_*$ in $Q_{2s+2}$ the
gradient of its path sums along coordinate-ordered paths
from the lower corner. Denote the result by $a$, so $da=r$.
For any positive edge the path to its tail followed by the
edge differs from the canonical path to its head by at most
$C(s+1)$ elementary square swaps. Hence
$$
           \|a\|_\infty\le C(s+1)L^{-2}\|r\|_2
$$
by (15). Choose a scalar cutoff $\chi$ equal to one on $Q_s$
and zero at sup distance at least $2s+1$ from $o$, with
slopes bounded by $1/(s+1)$, using the linear ramp in the
distance. Multiply each positive edge value of $a$ by
$\chi$ at its tail and extend by zero, giving a zero-boundary
array $u$. Put $v=du$. On every contributing square all
four edges lie in $Q_{2s+2}$. Subtract one common cutoff
value from all four multipliers. The common part of the
curl is that value times $r_f$, and the rest costs at most
$C\|a\|_\infty/(s+1)$. Thus $|v_f|\le C L^{-2}\|r\|_2$ on
at most $C(s+1)^4$ squares, proving the norm bound. On the
core $v=r$, so $Y(v)-x_*$ has zero curl there. A curl-free
additive field on the core is a gradient by the same path
sorting argument. It vanishes on its spanning tree, hence
everywhere there. This proves (16).

In particular the forest-frame core of $x_*+Y(z)$ coincides
exactly with the core of $Y(z+v)$, including after linkwise
exponentiation. Equations (14) and (16) give the claimed
translation cost. No assertion of a gap for arbitrary
physical-size observations follows from this local estimate.
