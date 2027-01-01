# A small-curvature gauge on a cubical three-sphere

[Arbitrary curvature](WILSON_VARIABLE_COLLAR.md) · [Least-action extension](WILSON_BOX_EXTENSION.md) · [Scattered link readings](WILSON_SCATTERED_LINKS.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

Work on the unit lattice. Identify $SU(2)$ with the unit quaternions
and use the Euclidean quaternion norm. Write $U_{yx}=U_{xy}^{-1}$
for reversed links and
$$
 U^g_{xy}=g(x)U_{xy}g(y)^{-1},\qquad
 |U^g_{xy}-1|=|g(x)U_{xy}-g(y)|.
$$
All norms use counting measure. Count each geometric edge or square once.
For a cubical complex $Q$ put
$$
 E_Q(U)=\sum_{f\subset Q}|1-U_{\partial f}|^2,
$$
where the sum runs over elementary squares and the ordered product
starts at any corner in either orientation. This energy is gauge invariant.
An edge norm on a face includes just the links contained in that face.

**Boundary gauge lemma.** Let $S=\partial[0,L]^4$ with its lattice
cells, $L$ a positive integer, and $E=E_S(U)$. There are absolute
constants $\eta_*>0,C<\infty$ such that $LE\le\eta_*$ implies the
existence of a single vertex gauge on $S$ with
$$
 \|U^g-1\|_{4,S}\le C L^{1/4}\sqrt E,\qquad
 \max_{T}\|U^g-1\|_{4,T}\le C\sqrt E.                         \tag{1}
$$
Here $T$ ranges over the two-dimensional faces of the large cube.
For $\partial[-R,R]^4$ take $L=2R$, so $E\le\epsilon/R$ suffices
with $\epsilon=\eta_*/2$, absorbing $2^{1/4}$ in the constant.
The proof below concerns the boundary only.

## 1. Grid estimates

Write $D_i$ for the forward first difference on a coordinate interval,
with output on the edges of that interval, and $D$ for the full
collection of differences. On a product of $d=2,3$ intervals of
vertices with cardinalities $m_i$ comparable to $L$, one has
$$
 \|u-\bar u\|_p\le C L\|Du\|_p,\qquad
 \max_x |u(x)-\bar u|\le C L^{1-d/p}\|Du\|_p\quad(p>d),       \tag{2}
$$
where the first inequality holds for $1\le p<\infty$.
Constants here can depend on $p,d$ and the fixed comparability
bounds. The estimates apply to Euclidean vector values.

For the first bound, the distance from the mean on a line is at most
the sum of the differences in norm along the line. Apply Hölder and
sum over the parallel lines. Telescope the successive coordinate
averages, using their contraction on $\ell^p$. For the second bound
intersect the rectangle with cubes about $x$ of radii $0,1,2,4,\ldots$
in the maximum norm, stopping at the first radius covering the rectangle.
Consecutive cardinalities have bounded ratio. For consecutive boxes
with larger radius $r\ge1$, their mean difference is bounded by the
$\ell^p$ deviation from the larger mean divided by the smaller
cardinality to power $1/p$. This costs $C r^{1-d/p}\|Du\|_p$
by the first bound and the side lengths of the intersections.
Summation gives (2).

In dimension three we also use
$$
 \|u\|_6+\max_{\text{coordinate sides }T}\|u\|_{4,T}
 \le C\big(\|Du\|_2+L^{-1}\|u\|_2\big).                       \tag{3}
$$
To see this, let $f=|u|^4$. For each direction $i$ the quantity
$$
 F_i(x_{\widehat i})=m_i^{-1}\sum_{x_i} f+\sum_{x_i}|D_i f|
$$
dominates $f$ everywhere on that line. By Cauchy–Schwarz, first
in $x_1$ on $\sqrt{F_2 F_3}$, then in $(x_2,x_3)$, we obtain
$$
 \sum f^{3/2}\le\sum\sqrt{F_1 F_2 F_3}
 \le\left(\prod_i \sum_{x_{\widehat i}}F_i\right)^{1/2}.
$$
Each factor in the product is at most
$C\|u\|_6^3(\|Du\|_2+L^{-1}\|u\|_2)$. Indeed,
$\sum |u|^4\le\|u\|_6^3\|u\|_2$ and on an edge $xy$,
$|Df|\le C(|u(x)|^3+|u(y)|^3)|Du|$. This proves the sixth-norm
bound by division when $u\ne0$. The fourth power on a side
perpendicular to $i$ is bounded in sum by $\sum F_i$, giving
the other bound. In particular a mean-zero vertex function on
$[0,L]^3$ satisfies $\|u\|_6\le C\|Du\|_2$.

On $Q=[0,L]^3$, represent an antisymmetric vector-valued edge array
by $a_i(x)$ on the positive edges. Its component rectangle has
$L$ vertices in the $i$ coordinate and $L+1$ in each other
coordinate, indexed by starting points. Put
$$
 \delta a=\sum_i D_i^*a_i,\qquad
 (da)_{ij}=D_i a_j-D_j a_i\quad(i<j),
$$
with the adjoints in counting measure. The vertex array $\delta a$
is minus the outgoing sum, including at boundary vertices. Expanding
the squares gives
$$
 \|da\|_2^2+\|\delta a\|_2^2
 =\sum_i\|D_i^*a_i\|_2^2+\sum_{i\ne j}\|D_j a_i\|_2^2.         \tag{4}
$$
In fact $\langle D_i^*a_i,D_j^*a_j\rangle
=\langle D_j a_i,D_i a_j\rangle$ for $i\ne j$ by moving the
adjoints across the different coordinate factors. On a line, $D_i^*$
gives all the successive differences of the component, up to sign,
including differences to zero at both ends. For $L=1$ both end
terms remain. Telescoping from zero gives
$\|a_i\|_2\le L\|D_i^*a_i\|_2$.
Applying (3) on each component rectangle therefore proves
$$
 \delta a=0\quad\Longrightarrow\quad
 \|a\|_6+\max_{T\subset\partial Q}\|a\|_{4,T}
 \le C\|da\|_2,                                              \tag{5}
$$
where $T$ runs over the six square sides of $Q$. For an edge
component tangential to $T$ its restriction is precisely a coordinate
side of the component rectangle.

## 2. A three-dimensional box

We prove that for absolute $K,\eta>0$, if $Q=[0,L]^3$,
$E=E_Q(U)$ and $LE\le\eta$, there is a gauge with $W=U^g$
satisfying
$$
 \delta\operatorname{Im}W=0,\qquad
 \|W-1\|_6+\max_T\|W-1\|_{4,T}\le K\sqrt E.                   \tag{6}
$$
The condition at a vertex uses all edges of the box there.

First consider any field $W$, setting $A=W-1$,
$a=\operatorname{Im}W$. Expanding the four factors around a square,
the imaginary part of the linear term is the signed curl of $a$.
Every term of order at least two is bounded by a constant times the
sum of $|A|^2$ on the four links, since $|A|\le2$. Each edge
meets boundedly many squares. Consequently
$$
 \|da\|_2\le \sqrt{E_Q(W)}+C\|A\|_4^2 .
$$
When $\|A\|_\infty\le1$, one has
$|a|^2=(1+\operatorname{Re}W)|A|^2/2\ge3|A|^2/4$.
By (5), for such a field with $\delta a=0$,
$$
 \|A\|_6+\max_T\|A\|_{4,T}
 \le H\left(\sqrt{E_Q(W)}+\sqrt L\|A\|_6^2\right),            \tag{7}
$$
using $\|A\|_4\le C L^{1/4}\|A\|_6$ on $O(L^3)$ edges.
Fix $K\ge 8H+1$. All subsequent smallness conditions on $\eta$
in this section depend only on fixed constants.

### Preliminary gauge by induction

Assume (6) for the smaller side lengths. We first find a gauge
$g_*$ with
$$
 V=U^{g_*},\qquad \|V-1\|_6\le C_0 K\sqrt E,                 \tag{8}
$$
where $C_0$ is absolute. For $L=1,2$, take $g_*(x)$ to be
the product along the path from the origin to $x$ in increasing
coordinate order. Appending a positive link to such a path and
restoring coordinate order takes at most $2L$ adjacent interchanges
of different directions. Each changes the product by at most $\sqrt E$
in norm, by one plaquette and invariance under unit multiplication.
This proves (8) for those sizes. It also proves (6) at every size
when $E=0$, so suppose $E>0$.

For $L\ge3$, use the eight corner subcubes of side
$M=\lceil2L/3\rceil<L$. Each has energy at most $E$, so the
inductive hypothesis applies. All contain the vertex $x_*$ with
each coordinate $\lfloor L/2\rfloor$. By constant left
multiplication take their gauges $g_i$ to satisfy $g_i(x_*)=1$.
On an overlap the transition $h_{ij}=g_i g_j^{-1}$ obeys
$$
 |h_{ij}(x)-h_{ij}(y)|
 \le |U^{g_i}_{xy}-1|+|U^{g_j}_{xy}-1|,                      \tag{9}
$$
by comparing $g_i(x)U_{xy}$ to $g_i(y)$ and likewise for $j$.
The overlap is a rectangle of side lengths at least $2M-L\ge L/3$.
By (2) with $p=6$ and the common value at $x_*$,
$$
 \sup |g_i-g_j|\le C K\sqrt{LE}.
$$

Use product weights $\theta_i$ formed from the two one-dimensional
functions
$$
 \theta_-(t)=\min\{1,\max\{0,(M-t)/(2M-L)\}\},\qquad
 \theta_+(t)=1-\theta_-(t).
$$
The weights sum to one, change by $O(1/L)$ per link, and if a
weight is positive at one endpoint then the entire link belongs
to that subcube. Define
$$
 G(x)=\sum_i\theta_i(x)g_i(x),\qquad g_*(x)=G(x)/|G(x)|.
$$
Here and below terms with zero weight can be omitted. The overlap
bound ensures $|G|\ge1/2$ after decreasing $\eta$. Along a link
write
$$
 G(x)U_{xy}-G(y)
 =\sum_i\theta_i(x)\big(g_i(x)U_{xy}-g_i(y)\big)
  +\sum_i(\theta_i(x)-\theta_i(y))g_i(y).
$$
In the second sum subtract one common active value $g_j(y)$ from
every $g_i(y)$. Its norm is at most $C K\sqrt{LE}/L$, giving
sixth-norm cost at most $C K\sqrt E$. The first sum has this
sixth-norm bound by induction and the fixed number of subcubes.
Normalization $q\mapsto q/|q|$ is $4$-Lipschitz on $|q|\ge1/2$
and commutes with right multiplication by unit quaternions.
This proves (8).

### Recovering the uniform constant

By (8) and small $\eta$ the field $V$ lies in a fixed small
neighborhood of identity on every link. Use the path
$$
 V_s=\frac{1+s(V-1)}{|1+s(V-1)|},\qquad 0\le s\le1 .
$$
It respects orientation reversal. Since
$|1+s(V-1)|^2=1-s(1-s)|V-1|^2$, the difference from the unnormalized
chord is $O(|V-1|^2)$, uniformly in $s$. Expanding each plaquette,
$(V_s)_{\partial f}-1=s(V_{\partial f}-1)
+O(\sum_{xy\subset\partial f}|V_{xy}-1|^2)$. Hence
$$
 \sqrt{E_Q(V_s)}
 \le \sqrt E+C\|V-1\|_4^2
 \le (1+C C_0^2 K^2\sqrt{LE})\sqrt E
 \le 2\sqrt E .                                               \tag{10}
$$

Let $I$ consist of $s$ for which there is a gauge $g$ with
$W=V_s^g$, $\delta\operatorname{Im}W=0$ and
$\|W-1\|_6\le K\sqrt E$. It contains zero and is closed by
compactness of the finite product of gauge groups. Every such
witness satisfies $\|W-1\|_\infty\le K\sqrt\eta\le1$. From
(7) and (10) its full left side in (6) is at most
$$
 H(2+K^2\sqrt\eta)\sqrt E < (K/2)\sqrt E.                     \tag{11}
$$

To prove openness at $s\in I$, hold this $g$ fixed and set
$W(t)=V_t^g$. On mean-zero imaginary-quaternion vertex arrays
$\xi$ consider the outgoing sum
$$
 F(\xi,t)_x=\sum_{y\sim x}
 \operatorname{Im}\big(\exp(\xi_x)W(t)_{xy}\exp(-\xi_y)\big).
$$
This has mean zero since reversal negates the imaginary part.
At $(0,s)$, $F=0$. On one edge the derivative in $\xi$ equals
$$
 \operatorname{Re} W_{xy}\,(\xi_x-\xi_y)
 +(\xi_x+\xi_y)\times\operatorname{Im}W_{xy}.
$$
Pairing the derivative $J=\partial_\xi F(0,s)$ with $\xi$
therefore gives
$$
 \langle\xi,J\xi\rangle
 \ge \tfrac12\|D\xi\|_2^2
 - C\|D\xi\|_2\|\xi\|_6\|\operatorname{Im}W\|_3
 \ge (\tfrac12-C K\sqrt{LE})\|D\xi\|_2^2.
$$
We used bounded vertex degree, (2)–(3) for mean-zero arrays and
$\|\operatorname{Im}W\|_3\le C L^{1/2}\|W-1\|_6$.
The coefficient is positive for our choice of small $\eta$.
The connected grid makes $J$ invertible on the mean-zero space.
For $t$ close to $s$, the map $\xi\mapsto \xi-J^{-1}F(\xi,t)$
has derivative norm at most $1/2$ on a sufficiently small ball
about zero and moves the center by less than half its radius.
Iteration gives a solution as small as desired by restricting $t$
further. The strict slack in (11) preserves the required sixth-norm
bound, proving openness.

Thus $I=[0,1]$. Composing at $s=1$ with the preliminary gauge
proves (6) with the original $K$. The constant $C_0$ in (8)
is independent of the side length and of the smallness threshold.
All restrictions on $\eta$ above are achieved by fixing it once,
after $K,C_0$ are fixed. This completes the induction.

## 3. Extending a transition on a union of sides

Let $P$ be a union of square sides of a three-cube $Q=[0,L]^3$.
We need the following configurations. Either $P=\partial Q$, or
one of $P$ and the union of the remaining sides consists of one,
two or three sides in distinct coordinate directions having a common
vertex. Both unions in the latter case are nonempty. In particular
the sides of $P$ are connected through whole shared edges.

Suppose $h:P\to SU(2)$ is specified at every grid vertex of $P$,
and $N=\|Dh\|_{4,P}$, with ordinary differences along the grid.
There are absolute $c,C>0$ such that $\sqrt L N\le c$ allows an
extension $H:Q\to SU(2)$ with
$$
 \|DH\|_{4,Q}\le C L^{1/4}N,\qquad
 \max_{T\subset\partial Q}\|DH\|_{4,T}\le C N.                 \tag{12}
$$
Indeed, (2) on each side with $p=4$, followed by chaining through
shared edges, bounds the oscillation by $C\sqrt L N$.
Multiply $h$ on the left by the inverse of a fixed value so
$\sup|h-1|\le C\sqrt L N$. We undo this translation at the end.

### Completing the boundary

If there are remaining sides, a uniformly bi-Lipschitz map takes
their union onto $P$, fixing the common boundary. Here is an
explicit construction on the continuous faces. Rescale to
$[-1,1]^3$, permute and reflect coordinates so the distinguished
collection of $q\le3$ sides with a common vertex is
$A=\bigcup_{i\le q}\{x_i=1\}$ on the cube. Let $B$ be the union
of the other sides. Put $z_i=3$ for $i\le q$ and $z_i=0$
otherwise. For any boundary point $x$, the ray $z+t(x-z)$
is in the cube precisely for $t_-(x)\le t\le t_+(x)$, where
$$
 t_-(x)=\max_{i\le q}\frac{2}{3-x_i},\qquad
 t_+(x)=\frac{1}{\max\{\max_{i\le q}(3-x_i)/4,\,
                              \max_{i>q}|x_i|\}} .
$$
The empty maximum in the second term is taken as zero. For $x\in A$,
the near endpoint is $x$ and the far endpoint belongs to $B$.
For $x\in B$, the far endpoint is $x$ and the near endpoint
belongs to $A$. The maps to the opposite endpoints are inverse
along each ray and fix $A\cap B$. Both are Lipschitz with absolute
constants by the formulas, since all denominators stay bounded away
from zero. Use the direction mapping the remaining sides to $P$.

Rescale back and round each image coordinate to the nearest integer,
breaking ties consistently. This leaves a boundary coordinate on
the intended side and fixes shared grid vertices exactly. The
resulting vertex map has bounded multiplicity since its unrounded
inverse is Lipschitz and rounding moves points a bounded distance.
Images of neighbors are within bounded distance and can be joined
in $P$ by grid paths of bounded length. On the same side take
coordinate paths, and on incident sides go via their common edge,
moving each constrained coordinate to that edge and matching the
remaining coordinate there. Opposite sides can occur for such a
pair only when $L$ itself is bounded, in which case use connectivity.
These paths have bounded congestion since each path using an edge
starts within bounded distance of it, the rounding multiplicity is
bounded and the vertex degree is bounded. Pull back the values of
$h$ by the rounded map. Along each path, the fourth power of the
endpoint difference is at most the cube of its length times the
sum of fourth powers on its edges. Thus the completed boundary
function $h_b$ satisfies
$$
 \|Dh_b\|_{4,\partial Q}\le C N,\qquad
 \sup|h_b-1|\le C\sqrt L N.
$$
These bounds also hold if $P=\partial Q$, with $h_b=h$.

### Filling the three-cube

Let $o$ be the center, $r(x)=\|x-o\|_\infty$ and
$\chi(x)=\max(0,4r(x)/L-1)$. For $r(x)\ge L/4$ round the radial
projection
$$
 o+\frac{L(x-o)}{2r(x)}
$$
to the boundary grid as above, calling the result $\pi(x)$.
Define $H$ by normalizing
$$
 1+\chi(x)(h_b(\pi(x))-1)
$$
to unit length, using $1$ in the inner region. The quantity being
normalized has length at least $1/2$ when $c$ is sufficiently
small. On the boundary $H=h_b$.

The unrounded projection is uniformly Lipschitz on the collar
$r\ge L/4$, by the formula and $|r(x)-r(y)|\le\|x-y\|_\infty$.
On each fixed radius it is an expansion with ratio between one
and two. There are at most $L+1$ distinct grid radii, so the
rounded projection has multiplicity at most $C L$. As before,
neighbor images can be joined by bounded length boundary paths,
now with congestion at most $C L$. Hence the part of the fourth
power sum due to changes of $h_b\circ\pi$ is at most $C L N^4$.
The cutoff changes by at most $4/L$ per edge, giving a further
bound
$$
 C L^3\left(\frac{\sqrt L N}{L}\right)^4=C L N^4.
$$
This covers edges crossing the inner cutoff since the inner weight
is zero. Normalization costs an absolute factor. Undoing the original
left translation proves (12).

## 4. Assembly on the four-cube boundary

Label its three-dimensional facets by the fixed coordinate and
endpoint, with $+i$ at $L$ and $-i$ at zero. Attach them in order
$$
 +1,\ +2,\ +3,\ +4,\ -1,\ -2,\ -3,\ -4 .
$$
On each facet let $f$ be a gauge supplied by (6), using its own
energy bounded above by $E$. It gives a fourth-norm bound
$C K L^{1/4}\sqrt E$ on the facet by Hölder and a trace bound
$K\sqrt E$ on every side.

Start with the first gauge. At each subsequent step the intersection
$P$ with the preceding union is a union of complete sides of the
new facet, since the opposite facet is disjoint. The successive
counts are $1,2,3,3,4,5,6$. In the first four cases the sides
in $P$ are in distinct coordinate directions and share a corner.
For counts four and five the omitted sides have this property.
Thus every step has one of the configurations in Section 3.

Let $g$ be the gauge on the preceding union. Suppose each previous
facet has fourth-norm bound $B L^{1/4}\sqrt E$ for its transformed
defect and trace bound $B\sqrt E$. On $P$ put $h=g f^{-1}$.
By (9) applied to the two frames and the side bounds,
$$
 \|Dh\|_{4,P}\le C(B+K)\sqrt E.
$$
Extend this transition by (12) and take $H f$ on the new facet.
It agrees with $g$ on the entire intersection. The defect on
a new edge obeys
$$
 |U^{H f}_{xy}-1|\le |U^f_{xy}-1|+|H(x)-H(y)|.
$$
This propagates both bounds with a new constant at most $C'(B+K)$
for a fixed $C'\ge1$, leaving all earlier gauges unchanged.
There are only seven extensions. The finitely many upper bounds
for $B$ obtained by this recursion are absolute, so one may
choose $\eta_*\le\eta$ in advance with
$C(B+K)\sqrt{\eta_*}\le c$ for all steps. Summing the fourth
powers over the eight facets and retaining the side bounds proves
(1).
