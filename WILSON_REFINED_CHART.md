# Wilson box readings at side proportional to the tenth root of the coupling

[Boundary energy](WILSON_HARMONIC_TAIL.md) · [Conjugation and record comparison](WILSON_POLYNOMIAL_BOXES.md) · [All-value estimates](WILSON_DENSE_BOXES.md) · [Reflected transfer](WILSON_SLAB_PERIODS.md)

## 1. Result

Use the ordinary periodic isotropic $SU(2)$ Wilson law in four dimensions,
with side $n\ge b$, probability Haar on the positive links and unscaled
price $S=\sum_f(1-\operatorname{Re}U_f)$ in unit quaternions, one
orientation per square. The density is proportional to $e^{-bS}$.
Distances are minimum periodic vertex sup distances, using link endpoints
for links. There is an absolute $C_0$ such that for sufficiently large
even $L$ we can use the scale
$$
                                b\ge C_0(4L)^{10}.                 \tag{1}
$$
Take translated cores $Q_{s_i}=o_i+[-s_i,s_i]^4$ of integer radii
$s_i\ge1$, pairwise at distance at least $4L$. Write
$$
        d_i=(s_i+1)^4,\qquad D=\sum_i d_i,\qquad
        D_2=\sum_i d_i^2\le L^2 .
$$
Let $X$ be all their positive links, $\mu$ its law, and $\mathcal E$
any information from links at distance at least $L$ from the cores.
For a real function $F(X)$ with positive finite ordinary variance using
links in a time slab of width $w$ ticks, assume $n-2w\ge16L$. With
the [touching reflected measure](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling)
and signed tick energy $E=E_i-E_j$, the estimates are
$$
 \boxed{\begin{aligned}
   \mathbb E\,\chi^2(\mathcal L(X\mid\mathcal E)\,\|\,\mu)
                     &\le C D_2/L^2,\\
   \frac{\nu_{F-\mathbb E F}(E\le\theta)}{\operatorname{Var}F}
                     &\le \min\{1,C e^{8L\theta}D_2/L^2\}
                           \qquad(\theta\ge0).
 \end{aligned}}                                                   \tag{2}
$$
The first estimate needs no slab assumption. At maximal $L$ and bounded
$L\theta$ this gives $O(D_2 b^{-1/5})$. The fraction vanishes for one
core of radius $o(b^{1/40})$, or for arbitrary joint functions of
$o(b^{1/5})$ separated cores of bounded radius. This includes events
of arbitrarily small positive probability.

We prove (2) by extending the [boundary moment](WILSON_HARMONIC_TAIL.md)
and [the normalized tilt argument](WILSON_POLYNOMIAL_BOXES.md#4-the-normalized-tilt-on-regular-boundaries).
The larger scale requires a relative error bound on the box integral,
an operator estimate for the forest gauge, and an additional square-sum
bound in the frame of the smaller cube. All three enter below.

## 2. Fixed coordinates and the two forest estimates

In a box $Q=[0,T]^4$ write $H$ for its unscaled price, including
boundary squares, $W$ for its boundary links and $B(W)$ for the
minimum of $H$ over interior links. An interior link has its three
transverse coordinates strictly interior. The conditional normalizer
at coefficient $t$ is $Z_W(t)=\int e^{-tH}\,dU_{\rm int}$. Use
counting norms and put
$$
               \lambda=\frac{T^5}{\sqrt b}\le\varepsilon ,
$$
where a sufficiently small absolute $\varepsilon>0$ will be fixed
below. We use $T=L,4L$ and also the pressure scale of §3.

Label the fourth coordinate as height. In the
[combined tree of the box](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss)
use a monotone boundary tree rooted at the lower corner. On the
bottom face the paths from that corner run in coordinate order
$1,2,3$. This is obtained by decreasing the highest nonzero
coordinate first on the way to the root whenever a coordinate is
zero. Without a zero coordinate preserve one coordinate at $T$ and
decrease some other coordinate. On strictly interior vertices take
the descending vertical forest. In a box with a measured core,
modify the forest as follows. At every core vertex except its
lower corner descend within the core by coordinate order towards
that corner. At the lower corner resume vertical descent. Every
parent step decreases the coordinate sum and every root path is
monotone. We use this modification only for a central core of radius
$s$ with $s+1\le T^{1/4}$.

Gauge the boundary tree to identity, then the interior forest with
boundary held fixed. Undoing the latter gauge amounts to independent
Haar rotations at strictly interior vertices, independent of the
remaining gauge-fixed field. We use the exact
[coordinate decomposition (3)](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral)
in scaled logarithms $U_e=\exp(x_e/\sqrt b)$, zero on the tree.
With $d$ the additive curl, it is
$$
             x=x_*+Yz,\qquad dx=r+z,\qquad
             z\in\mathcal D,\quad r\perp\mathcal D .              \tag{3}
$$
Here $\mathcal D$ is the range of the curl of zero-boundary edge
arrays, with all three colors. Its dimension is $3m_T$ for
$m_T=(3T+1)(T-1)^3$. The shift $r$ is the perpendicular component
of the curl of the boundary logs extended by zero, and $x_*$ is
its primitive with the required boundary and tree values. The
map $Y$ is the inverse curl in the zero-boundary forest gauge.
It acts separately and identically in the three colors.
These facts and the tree estimate below are independent of the
coupling restriction in the earlier chart comparison.

For any tree-zero field, the [loop contraction (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss)
gives
$$
 \max_e|1-U_e|\le C\sqrt T\,\|(1-U_f)_f\|_2,\qquad
 \|x\|_\infty\le C\sqrt T\,\|dx\|_2 .
$$
In particular each scalar row of $Y$ has Euclidean norm at most
$C\sqrt T$. We also have
$$
                \|Y\|_{\rm HS}\le C T^{5/2},\qquad
                \|Y\|_{\rm op}\le C T^{3/2}.                     \tag{4}
$$
The first follows by counting the rows. For the second, take the
vertical forest first. Write $y=Yz$. Each horizontal component at
heights $1,\ldots,T-1$ is the sum, up to sign, of the corresponding
vertical face values of $z$ below that height. Indeed the bottom
value and every vertical link below the last strip are zero.
Summing the squared lengths of the partial sums costs at most
$T^2\|z\|_2^2$ up to an absolute factor. The top-strip vertical link
array $k$ is zero on the spatial boundary. Its spatial differences
are sums, up to sign, of the vertical face values through all
heights, since the top horizontal links are zero too. Hence
$\|\nabla k\|_2\le C\sqrt T\|z\|_2$, and telescoping from a spatial
wall gives $\|k\|_2\le CT^{3/2}\|z\|_2$.

For the modified forest the two primitives differ by a gradient
with potential zero on the boundary. Indeed their difference has
zero curl, and its potential is constant on the connected boundary.
The potential can change only on vertical columns in the spatial
projection of the core, since elsewhere both primitives vanish on
the whole descending path to the boundary. Thus at most
$CT(s+1)^3$ link rows can differ. Using the row bound on both
matrices gives a Hilbert–Schmidt norm of their difference at most
$CT(s+1)^{3/2}\le CT^{11/8}$. This proves (4).

## 3. Relative chart error and the boundary energy tail

Let $\gamma_v$ be the Gaussian of covariance $vI$ on $\mathcal D$,
and $\gamma=\gamma_1$. With $D_{\rm curl}$ the curl restricted to
the free coordinates, put
$$
 G_T(t)=(2\pi^2)^{-m_T}t^{-3m_T/2}
           \int_{\mathbb R^{3m_T}}
                   e^{-\|D_{\rm curl}X\|^2/2}\,dX .
$$
Define $u(z)=T^{-1/2}\|Yz\|_\infty$. The row bound gives
$$
           u(z)\le C\|z\|,\qquad
           \int e^{a_0u(z)^2}\,d\gamma_v\le C T^4
                      \quad (1\le v\le2)                          \tag{5}
$$
for an absolute $a_0>0$. Bound the exponential of the maximum by
the sum over links and use the three scalar Gaussian moments per
link. In particular these Gaussians give mass at least $1/2$ to
the intersection of $u^2\le C\log T$ and $\|z\|\le K T^2$ for
fixed sufficiently large $C,K$. The tail of the latter ball alone
is $e^{-cT^4}$ by the exponential moment of $\|z\|^2/8$.

Write
$$
   \sqrt b\,(U_f(x)-1)=(dx)_f+R_f(x),\qquad
   J(x)=2\sum_{e\ {\rm free}}\log
                \frac{\sin(|x_e|/\sqrt b)}{|x_e|/\sqrt b}.
$$
Use the continuous value at zero and embed $dx$ in the imaginary
coordinates of the quaternion array. Taylor expansion on each
square gives
$$
 \|R(x)\|\le C b^{-1/2}\Big(\sum_e |x_e|^4\Big)^{1/2}
               \le C T^2 b^{-1/2}\|x\|_\infty^2,\qquad
 |J(x)|\le C T^4 b^{-1}\|x\|_\infty^2.                             \tag{6}
$$
These estimates hold whenever the unscaled logs are uniformly
small. Each link occurs in at most six squares.

If $bH\le J_0 T^4$ for a fixed $J_0$, the group tree estimate
and the angle bound by a constant times the chord give
$\|x\|_\infty\le C_{J_0}T^{5/2}$ for the scaled principal logs.
They are in the small chart since $\sqrt b\ge T^5$. By (6)
we then have $\|dx\|\le C_{J_0}T^2$ for $\lambda\le1$.
Conversely all additive arrays in (3) with
$\|r\|,\|z\|\le K T^2$ are in an injective principal chart
by the additive tree estimate, for every fixed $K$ and large $T$.
There
$$
 \begin{aligned}
   \|x\|_\infty&\le C\sqrt T\,(\|r\|+u),\\
   \|R(x)\|&\le C\lambda T^{-2}(\|r\|^2+u^2),\\
   \left|bH-\tfrac12\|r+z\|^2\right|+|J(x)|
       &\le C_K\lambda(\|r\|^2+u^2).                              \tag{7}
 \end{aligned}
$$
Indeed $\|r+z\|\le 2K T^2$, $u\le CK T^2$ and $\lambda\le1$,
so both the cross term and the squared remainder have the stated
bound. The price comparison holds also with any individual weights
in $[0,1]$ on the two square sums. Keeping $u^2$ in (7) allows
use of (5) under Gaussian integration.

### Fixed boundaries

For $bB(W)\le100 T^4$ a minimizer supplies small boundary logs
and $\|r\|\le C T^2$. Applying (7) to the minimizer and to the
trial $z=0$, and using $u\le C\|z\|$ on the former, gives
$$
       (\tfrac12-C\lambda)\|r\|^2\le bB(W)
                              \le(\tfrac12+C\lambda)\|r\|^2 .       \tag{8}
$$
We choose $\varepsilon$ small enough that the positive quadratic
term in $z$ absorbs the error proportional to $\|z\|^2$.

For $b/2\le t\le b$ the integral on $\|z\|\le K T^2$ has
measure in $z$ equal to
$$
     G_T(t)e^{-t\|r\|^2/(2b)}
             \exp\big(O_K(\lambda(\|r\|^2+u^2))\big)\,d\gamma_{b/t}.
$$
This follows by the [affine Jacobian calculation](WILSON_HARMONIC_TAIL.md#integral-and-likelihood-at-a-given-boundary)
using (7). For sufficiently large fixed $K$ this yields
$$
       \log Z_W(t)=\log G_T(t)-\frac{t}{2b}\|r\|^2
                            +O_K(\lambda\|r\|^2+\log T).           \tag{9}
$$
For the upper bound on the ball use (5) with $C_K\lambda\le a_0$.
For the lower bound use the intersection of mass at least $1/2$
after (5). To control the complement, the
[Dirichlet integral bounds (4)](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral)
give $Z_W(t/2)/G_T(t)\le e^{CT^4}$. Choose an absolute $J_0$
so large that $e^{-J_0T^4/4}Z_W(t/2)$ is smaller by a factor
$e^{-cT^4}$ than the above lower bound on the ball. This choice
is possible before fixing $K$ or $\varepsilon$. In the lower
bound only the fixed subregion from (5) is needed, with the
absolute bound on $\|r\|/T^2$ from the minimizer. Then choose $K$
so large that $bH\le J_0T^4$ implies $\|z\|\le K T^2$ in the
chart. Outside the ball the integral is at most the displayed
tail by $t\ge b/2$. This proves (9) and gives conditional mass
at most $e^{-cT^4}$ outside the ball. We can fix $K$ twice as
large so that the same mass estimate holds outside its half.
All subsequent smallness conditions on $\varepsilon$ use this
fixed choice.

### The pressure comparison

Put $\ell=\lfloor(\varepsilon\sqrt b)^{1/5}\rfloor$,
$V=n^4$ and $N=\lfloor n/\ell\rfloor^4$. We claim
$$
           V^{-1}\log[Z(b/2)/Z(b)]
                          =\tfrac92\log 2+O(1/\ell).              \tag{10}
$$
The [packing proof of the pressure estimate](WILSON_HARMONIC_TAIL.md#4-pressure-at-two-temperatures)
uses just two local bounds before counting the fixed links.
We verify both here at $T=\ell$. Let $\Psi$ be $H$ with fixed
square prices multiplied by $1/8$. At any boundary and
$t=b/2,b$,
$$
        \int e^{-t\Psi}\,dU_{\rm int}\le e^{CT^3}G_T(t).
$$
The part $t\Psi>J_1T^4$ is at most $e^{-J_1T^4/2}e^{CT^4}G_T(t)$
by the same Dirichlet bound, which uses only variable squares.
Fix $J_1$ sufficiently large. The other part satisfies
$bH\le16J_1 T^4$, hence lies in some fixed chart ball as above.
Only the shift has nonzero rows on fixed faces. Thus the weighted
quadratic form is at least $\|z\|^2+\|r\|^2/8$, since the cross
term is unchanged and zero. Apply (7), taking $\varepsilon$
small enough to absorb the error proportional to $\|r\|^2$
by $t\|r\|^2/(16b)$. The integral of the remaining exponential
in $u^2$ costs at most $CT^4$ by (5), sufficient in the stated
logarithmic bound.

If all boundary link angles in the given frame are at most
$t^{-1/2}$, the second local bound is
$$
        \int e^{-tH}\,dU_{\rm int}\ge e^{-CT^3}G_T(t).
$$
Gauge only the vertical forest. The boundary logs scaled by
$\sqrt b$ have norm at most $\sqrt2$ individually and their
zero extension has curl $r_0$ with $\|r_0\|^2\le CT^3$.
Write the free zero-boundary array as $Yz$. Restrict to the
symmetric event of mass at least $1/2$ after (5). There
$\|x\|_\infty\le C\sqrt{T\log T}$ and $\|dx\|\le CT^2$,
so (6) bounds the price and Haar log errors by $C(1+\log T)$.
Average $z$ and $-z$ under $\gamma_{b/t}$ to bound the integrated
exponential cross term with $r_0$ from below by the mass of
the event. The constant price loss is at most $CT^3$.

Now apply the [shared-wall count](WILSON_MEAN_DIRECT.md#6-a-separate-refinement-from-the-shared-walls).
There are $d_\partial=3V+1-Nm_\ell$ fixed links after their
connected graph is gauged on a tree. The lower bound restricts
them to the above caps. The upper bound retains half the price
on fixed squares, since each is in at most four boxes. Open
chains on the disjoint three-dimensional wall pieces give
$J_\partial=8N(\ell-2)^2(\ell-1)$ factors $Ct^{-3/2}$. Hence
$$
 G_\ell(t)^N t^{-3d_\partial/2}e^{-CV/\ell}
        \le Z(t)\le G_\ell(t)^N t^{-3J_\partial/2}e^{CV/\ell}.
$$
Here $d_\partial-J_\partial=O(V/\ell^2)$ by the count there
and $n\ge b$, and $\log b=O(\ell)$ at fixed $\varepsilon$.
Since $G_\ell(t)$ is proportional to $t^{-3m_\ell/2}$ at
both temperatures, this proves (10).

### Marked cells

For $T\le\ell$ the [marked-cell inequality](WILSON_HARMONIC_TAIL.md#5-marking-and-cancellation)
and (10) give
$$
 \log\mathbb E_b e^{bH/2}
 \le (T+2)^4 V^{-1}\log[Z(b/2)/Z(b)]
 \le \tfrac32 m_T\log2+CT^3 .
$$
On $bB(W)\le100T^4$, subtracting the two versions of (9) gives
$$
 \log[Z_W(b/2)/Z_W(b)]
 \ge\tfrac32 m_T\log2+(\tfrac14-C_K\lambda)\|r\|^2-C_K\log T
 \ge\tfrac32 m_T\log2+bB(W)/4-C_K\log T
$$
by (8) after fixing $\varepsilon$ sufficiently small. On the
rest the conditional log moment is at least $bB(W)/2$ by the
minimum, enough since $m_T\le3T^4$. The ratio of integrals is
the conditional moment of $e^{bH/2}$. Averaging cancels the
leading volume terms and proves
$\mathbb E_b e^{bB(W)/4}\le e^{CT^3}$.
In particular, except with probability $e^{-cT^3}$,
$$
 bB(W)\le CT^3,\qquad \|r\|\le CT^{3/2},\qquad
       \max_{f\subset[T/4,3T/4]^4}|r_f|\le CT^{-1/2}.             \tag{11}
$$
Use (8) and the [deterministic harmonic estimate (15)](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation)
for the last two assertions. Call such boundary data good.

## 4. A first concentration bound for good boundaries

In this section $T=L$ or $4L$. At fixed good $W$ write
$\mathcal B_T=\{\|z\|\le KT^2\}$ for the chart ball in §3.
The actual law restricted to this ball at coefficient $b$ is
proportional relative to $\gamma$ to $e^{G(z)}$ with
$$
          G(z)=-\langle z+r,R(x)\rangle-\tfrac12\|R(x)\|^2+J(x).
                                                                    \tag{12}
$$
We will use an initial bound on its normalized second moment.
The error in (7) can have size $T^3$ on a good boundary. The
constant part of (12) is immaterial to normalization.

Put $R_*=R(x_*)$, $A_*=D_z R(x_*+Yz)|_{z=0}$ and let $\Pi$
project quaternion face arrays orthogonally onto the imaginary
subspace $\mathcal D$. Taylor's formula gives
$$
 \begin{aligned}
   \|x_*\|_\infty&\le CT^2,\qquad
   \|R_*\|\le C\lambda T,\qquad
   \|A_*\|_{\rm HS}\le C\lambda T^{-1/2},\\
   R(x)&=R_*+A_*z+Q(z),\qquad
                     \|Q(z)\|\le C\lambda T^{-2} u(z)^2 .
 \end{aligned}                                                     \tag{13}
$$
The first bound follows from the tree estimate and (11). The
second derivatives of the scaled face product with respect to
its four scaled edge logs have size $C/\sqrt b$ in the chart,
and the first derivative of the remainder vanishes at the
origin. Thus the scalar derivative rows at $x_*$ after composition
with $Y$ have norm at most $C\|x_*\|_\infty\sqrt T/\sqrt b$.
Summing their squares over $O(T^4)$ outputs gives the third
bound. For the Taylor remainder use $CT^2\|Yz\|_\infty^2/\sqrt b$.

Set $a_*=-\Pi R_*-A_*^*r$, so $\|a_*\|\le CT$ by (11) and
(13). On $\mathcal B_T$,
$$
 \left|G(z)-G(0)-\langle a_*,z\rangle+\langle z,A_*z\rangle\right|
                  \le CT^2+C_K\lambda u(z)^2.                    \tag{14}
$$
Indeed $\|z+r\|\le (K+1)T^2$ for large $T$, so its pairing with
$Q(z)$ costs at most $C_K\lambda u^2$. From (6) with
$\|x\|_\infty\le CT^2+\sqrt T\,u$ we have
$$
 \|R(x)\|^2+\|R_*\|^2\le C\lambda^2(T^2+T^{-4}u^4)
                         \le C\lambda^2T^2+C_K\lambda^2u^2 .
$$
The last step uses $u\le CK T^2$. The two Haar logs cost at
most $C\lambda^2(T^{-2}+T^{-5}u^2)$. This proves (14).
The coefficient of $u^2$ here can be taken independently of
the threshold constant in (11). For the inner product
with $Q(z)$ only $\|r\|\le T^2$ is used, and the fourth power
in the other bound is split using $(a+b)^4\le8(a^4+b^4)$.

Choose $\varepsilon$ small enough also that
$6C_K\varepsilon\le a_0$ in (14). Then
$$
   \int_{\mathcal B_T} e^{2|G(z)-G(0)|}\,d\gamma\le e^{CT^2}.
                                                                    \tag{15}
$$
Apply Hölder with three factors to (14). The linear Gaussian
moment with coefficient six costs at most $2e^{18\|a_*\|^2}$.
The term with $u^2$ is bounded by (5). For the remaining quadratic
term the symmetric part of $\Pi A_*$ on $\mathcal D$ has
eigenvalues $\sigma_j$ of squared sum at most $C/T$. For large
$T$, $12\max|\sigma_j|\le1/2$, and
$$
  \int e^{6|\langle z,A_*z\rangle|}\,d\gamma
       \le \prod_j(1-12|\sigma_j|)^{-1/2}
       \le \exp(C\textstyle\sum_j|\sigma_j|)
       \le e^{CT^{3/2}} ,
$$
using $\dim\mathcal D\le9T^4$. This establishes (15).
By Cauchy–Schwarz the integral of $e^{G-G(0)}$ on the ball
is at least $\gamma(\mathcal B_T)^2$ divided by the integral
of $e^{-(G-G(0))}$ there, hence at least $e^{-CT^2}$.
The second moment against $\gamma$ of the true restricted
density is consequently at most $e^{CT^2}$. Its omitted mass
is at most $e^{-cT^4}$ by §3.

All smallness decisions can now be made in order. Fix the
cutoffs $J_0,J_1$ and the chart radii using $\lambda\le1$ as
in §3. The error absorptions in (7)–(10), the coefficient
comparison for (11), and the coefficient of $u^2$ in (14)
require only a finite list of upper bounds on $\varepsilon$
depending on those fixed radii and absolute tree constants.
Choose it once and take $C_0=\varepsilon^{-2}$ in (1). Then
choose the good boundary constants in (11), increasing the
lower threshold on $L$ if necessary. None of these decisions
depends on the number of boxes.

We record two consequences. For any prescribed constant $A>0$,
with conditional probability at least $1-e^{-A T^2}$, the chart
holds and
$$
 \begin{aligned}
 \max_j |\langle w_j,z\rangle| &\le C_A T^{3/2}
       &&\text{for a fixed list of }O(T^4)\text{ rows of norm }
                                                       O(\sqrt T),\\
 \|Fz\| &\le C_A T^3
       &&\text{for a fixed map with }\|F\|_{\rm HS}\le CT^{5/2},
                                        \quad\|F\|_{\rm op}\le CT^2 .
 \end{aligned}                                                     \tag{16}
$$
The tests may be chosen separately at each fixed boundary.
The constants can depend on the displayed row and operator
bounds. Under $\gamma$ use the union bound for the first
line. For the second, $\mathbb E_\gamma\|FZ\|\le\|F\|_{\rm HS}$
and the Lipschitz constant is $\|F\|_{\rm op}$. The
[Gaussian rotation inequality (5)](WILSON_POLYNOMIAL_BOXES.md#2-conditional-coordinates-and-gaussian-estimates)
gives a Gaussian tail with this Lipschitz scale. Both Gaussian
failure exponents can be made arbitrarily large multiples of
$T^2$ by increasing $C_A$. Apply Cauchy–Schwarz with the second
moment just proved, and add the omitted mass, to obtain (16).

## 5. The smaller tree in the larger cube

Use the concentric boxes of side $L$ and $4L$, the smaller one
with its central core tree. For every prescribed $A>0$ we claim
that the boundary of the smaller cube, except with probability
at most $e^{-A L^2}$, is good and has
$$
                 \|x_*\|_\infty\le C_A L^{3/2},\qquad
                 \|x_*\|_2\le C_A L^3.                            \tag{17}
$$
Call these boundaries regular. The square-sum estimate is needed
to make $\|R(x_*)\|$ small on the larger scale (1).

Work first in the larger cube with good boundary. Close each
edge of the smaller cube by the paths in its own combined tree.
The scaled additive circulation splits into the circulations of
the larger $x_*$ and $Yz$. Each smaller loop lies in the middle
half of the larger cube. Its word has length $O(L)$, so sorting
the steps uses $O(L^2)$ swaps within this smaller cube. By (11)
the deterministic circulation has length at most $CL^{3/2}$.
For the random circulation the scalar row norm is at most
$C\sqrt L$. Indeed restrict the larger additive field to the
smaller box, subtract the gradient given by its smaller tree
path sums, and apply the smaller tree inequality to the resulting
tree-zero field, whose curl is the restriction of $z$. By
(16) all random circulations are bounded by $C_A L^{3/2}$
simultaneously, up to the indicated tail probabilities.

For the square sum, distinguish the following edges in the
smaller cube. Put aside all edges with an endpoint on its
boundary, and all edges with an endpoint on a vertical column
above or below the spatial projection of the core, including
the core itself. There are at most
$C(L^3+L(s+1)^3)\le CL^3$ such edges. Their total squared
circulation is at most $C_A L^6$ by the individual bounds.
All remaining vertical edges are on the tree. For each remaining
horizontal edge, both tree paths run along the bottom in
coordinate order, then vertically. The additive circulation
is a signed sum of at most $CL$ distinct faces. Move the
horizontal step down the vertical strip to the bottom, then
interchange that step with the later-coordinate steps on
the bottom. Each interchange uses one square. Hence the
deterministic part of each such sum is at most $C\sqrt L$
by (11).

For the random parts on these horizontal edges let $F$ map
the larger face array to the signed sums just described.
Every row has absolute sum $O(L)$, with entries of magnitude
at most one. Every column has absolute sum $O(L^3)$. To
see the latter, fix a square and the direction $i$ of the
target horizontal edge. Each square used spans direction
$i$ and has lower $i$-coordinate equal to that edge's lower
$i$-coordinate. There are at most $(L+1)^3$ choices of
the other coordinates. There are only three choices of $i$.
Thus the operator norm is at most $CL^2$ by Cauchy–Schwarz
with the row and column sums, and the Hilbert–Schmidt norm
is at most $CL^{5/2}$. Restricting to $\mathcal D$ preserves
the upper bounds. Apply the second line of (16). The total
Euclidean norm of all additive circulations is at most
$C_A L^3$ with the required probability.

For the exact group word, the larger scaled logs on this event
are bounded by $C_A L^2$. This uses (13) for the larger $x_*$
and (16) for the rows of the larger $Y$. The sum of unscaled
log lengths along one word is at most $C_A L^3/\sqrt b=o(1)$.
Its product differs from one plus its additive linear term by
at most a constant times the square of that sum, by expanding
the exponentials in order. Multiplication by $\sqrt b$ therefore
costs at most $C_A L^6/\sqrt b\le C_A L$ per word, or $C_A L^3$
in Euclidean norm over the edges. The norm of a chord is
conjugation invariant and its principal angle is at most
$\pi/2$ times that norm. The loop chords are exactly the
smaller tree-gauge link chords. Thus the **actual** scaled
log array in the smaller combined tree gauge satisfies both
bounds of (17) with the stated types of constants.

Finally, on a good smaller boundary the smaller chart and
(16) applied to $Y$ using (4) give the same bounds for its
random part $Yz$. On the intersection subtract $Yz$ from the
actual smaller array. The difference is $x_*$ for that boundary.
All events have been estimated under the original Wilson law,
averaging the conditional bounds at the relevant boundary.
Use (11) on both cubes and (16) with a larger prescribed
exponent to absorb the finite union. This proves (17).
No independence between the two cubes was used.

## 6. The normalized log density on a regular boundary

Fix a regular smaller boundary and take $T=L$. Use the closed
convex set
$$
  \mathcal C=\{z:\|z\|\le KL^2,\quad \|Yz\|_\infty\le K' L^{3/2}\}.
$$
By the choice of $K$ in §3 and (16), the complement of
$\mathcal C/2$ costs at most $e^{-A L^2}$ under both the
conditional law and $\gamma$, for any fixed $A$ by taking
$K'$ large enough. All constants in this section may depend
on these fixed choices. Write $M=\|x\|_\infty\le CL^{3/2}$
on $\mathcal C$, $A(z)=D_zR(x_*+Yz)$ and $A_*=A(0)$.
We obtain
$$
 \begin{aligned}
  \|R(x)\|&\le C,\qquad \|R_*\|\le C L^{-1/2},\\
  \|A(z)\|_{\rm HS}&\le C L^{-1},\qquad
  \|A(z)\|_{\rm op}\le C L^{-2},\qquad
  \|\nabla_z J\|\le C L^{-4}.
 \end{aligned}                                                     \tag{18}
$$
For the first two use (6), in particular
$\|R_*\|\le C b^{-1/2}\|x_*\|_\infty\|x_*\|_2$ by (17).
The derivative in link coordinates has operator norm at most
$CM/\sqrt b$ by bounded incidence and the facewise second
derivative bound. Compose with the two norms in (4). For $J$
the individual derivatives are $O(M/b)$, giving at most
$CL^{9/2}M/b$ even when adding their norms after composition
with the rows of $Y$.

Equation (12) now gives $\|\nabla G\|\le C$ on $\mathcal C$,
including the factor $\|z+r\|\le CL^2$ multiplying the operator
norm in (18). Extend $G$ to a globally $C$-Lipschitz function
by the infimum of $G(y)+C\|z-y\|$ over $y\in\mathcal C$. Define
$$
           \ell_W=-\Pi R_*-A_*^*r,\qquad
           \rho_W=e^G/\mathbb E_\gamma e^G .
$$
By (11) and (18), $\|\ell_W\|\le CL^{-1/2}$. We will prove
for each fixed $1\le p<\infty$
$$
 \boxed{\displaystyle
   \|\rho_W(Z)-1-\langle\ell_W,Z\rangle\|_{L^p(\gamma)}
                      \le C_p/L,\qquad
   \|\rho_W\|_p+\|1/\rho_W\|_p\le C_p .}                            \tag{19}
$$

On $\mathcal C$ the gradient of $G-\langle\ell_W,z\rangle$
is the sum of five terms
$$
  -\Pi(R(x)-R_*),\quad -A_*^*z,\quad
  -(A(z)-A_*)^*(z+r),\quad -A(z)^*R(x),\quad \nabla_z J .
$$
We bound their Gaussian $L^p$ norms with the indicator of
$\mathcal C$. It suffices to take $p\ge2$. The first term
costs at most $C L^{3/2}b^{-1/2}\|\,\|YZ\|\,\|_p\le C_p/L$
using the segment from zero to $z$ and
$\|\,\|YZ\|\,\|_p\le C_p\|Y\|_{\rm HS}$. The second is at most
$C_p\|A_*\|_{\rm HS}\le C_p/L$ by the same scalar Gaussian
moment estimate. The last two terms are bounded by (18).

For the third term, first apply the transposed derivative
difference in link coordinates to $z+r$, then $Y^*$. Bounded
incidence and (4) give
$$
 \|(A(z)-A_*)^*(z+r)\|
 \le \frac{C L^{3/2}}{\sqrt b}
       \left(\sum_f |z_f+r_f|^2
                        \sum_{e\subset f}|(Yz)_e|^2\right)^{1/2}.
$$
In fact the change of a derivative on one face is bounded by
$C/\sqrt b$ times the sum of its four link changes. Each link
receives at most six face contributions. By Hölder the Gaussian
$L^p$ norm of $|Z_f+r_f|\,|(YZ)_e|$ is at most
$C_p(1+|r_f|)\sqrt L$ since a face coordinate of $Z$ has
bounded variance. Summing the squares of these bounds gives
at most $C_p L(L^4+\|r\|^2)\le C_p L^5$ for the squared
$L^p$ norm of the square root. Hence this term costs
$C_p L^4/\sqrt b\le C_p/L$ as required.

Off $\mathcal C$ use the global Lipschitz bound and the
exponentially small Gaussian probability. The
[Gaussian rotation inequalities (5)](WILSON_POLYNOMIAL_BOXES.md#2-conditional-coordinates-and-gaussian-estimates)
therefore give, for $g=G-\mathbb E_\gamma G$,
$$
  \|g-\langle\ell_W,Z\rangle\|_p\le C_p/L,\qquad
  \|g\|_p\le C_p L^{-1/2},\qquad
  \mathbb E_\gamma e^{qg}\le C_q\quad(q\in\mathbb R\text{ fixed}).
$$
The gradient estimate for the Lipschitz extension follows by
mollification as in that proof, since the interior gradients
are smooth and the boundary of $\mathcal C$ has measure zero.
Use $|e^g-1-g|\le g^2(1+e^g)$ and Hölder. The error in the
exponential is $O_p(1/L)$ and its integral differs from one
by $O(1/L)$ since $\mathbb E g=0$. This proves (19), including
the inverse moment bound by the negative exponential moments.

On $\mathcal C$ the true conditional law is $c_W\rho_W\,d\gamma$.
Both laws have mass exponentially close to one there, for
the extended tilt by Hölder and (19). Thus
$|c_W-1|\le e^{-A L^2}$ for any required fixed $A$ by using
a sufficiently large exponent for the initial tail bounds.
This comparison uses masses after normalization, without
requiring $G(0)$ to be small.

## 7. From the chart to the full record

We give the final comparison to track the exceptional probabilities
at this scale. In a core of radius $s_i$, the doubled box of
radius $2s_i+2$ lies in the middle half of its side-$L$ cube
for all sufficiently large $L$. The [localized translation (16)](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation)
is a deterministic estimate in (3). It gives, by (11), a vector
$v_W\in\mathcal D$ with
$$
      \|v_W\|^2\le C d_i/L,\qquad
           (x_*+Yz)|_{Q_{s_i}}=Y(z+v_W)|_{Q_{s_i}} .             \tag{20}
$$
Indeed the local primitive of $r$ after subtracting coordinate
path gradients has sup norm at most $C(s_i+1)L^{-2}\|r\|$.
Cut it off to zero across the doubled box and take its curl.
The curl has norm at most $C(s_i+1)^2 L^{-2}\|r\|$. On the
core its tree-zero primitive agrees with $x_*$ since the two
have identical curl and vanish on the same spanning tree.

Use $h=z+v_W$. The globally normalized density in this variable
against $\gamma$ is
$$
     q_W(h)=\rho_W(h-v_W)
                   \exp(\langle h,v_W\rangle-\|v_W\|^2/2).
$$
It has bounded positive and inverse moments of every fixed
order. Indeed $\|v_W\|\le C$ as $d_i\le L$, and Gaussian
translation followed by Hölder gives
$\|f(\cdot-v_W)\|_p\le C_p\|f\|_{2p}$. Using (19) and the
first-order expansion of this Gaussian exponential, we get
$$
        q_W(h)=1+\langle h,\ell_W+v_W\rangle+O_p(d_i/L)
$$
in each fixed Gaussian $L^p$. The exponential remainder costs
$C_p\|v_W\|^2$, and both the translated scalar term and the
product of the two linear terms cost at most
$C_p\|\ell_W\|\|v_W\|\le C_p\sqrt{d_i}/L$.

The common output kernel uses $\exp((Yh)_e/\sqrt b)$
on the core and applies independent Haar vertex gauges.
On the true chart it recovers the raw conditional core links
by (20) and the independence of the forest variables. Simultaneously conjugating
the input by any of $1,\mathbf i,\mathbf j,\mathbf k$ preserves
the kernel, since the conjugation is absorbed by the Haar
gauges. These four actions preserve $\mathcal C$ and $\gamma$
and sum to zero on the three colors. As in [the conjugation
argument](WILSON_POLYNOMIAL_BOXES.md#8-removing-the-linear-response-by-conjugation),
the averaged density $\bar q_W$ therefore satisfies
$$
  \|\bar q_W-1\|_p\le C_p d_i/L,\qquad
                   \|1/\bar q_W\|_p\le C_p
$$
by the linear cancellation and Jensen. For two regular boundaries,
normalization and Hölder now give
$$
   \int\frac{\bar q_W^2}{\bar q_{W'}}\,d\gamma
     =1+\int\frac{(\bar q_W-\bar q_{W'})^2}{\bar q_{W'}}\,d\gamma
     \le 1+C d_i^2/L^2 .                                        \tag{21}
$$

Let $P_W$ denote the actual conditional law on this core and
$P_W^0$ its subprobability with $z\in\mathcal C/2$. The translations
are in $\mathcal C/4$ since they have bounded norms and the
scalar rows of $Y$ have norm $O(\sqrt L)$. In the common $h$
variable the numerator after averaging is supported in
$3\mathcal C/4$ and bounded by $c_W\bar q_W\,d\gamma$. On that
set the denominator after any conjugation and subtraction of
$v_{W'}$ lies in the chart $\mathcal C$. Thus one can use the
submeasure $c_{W'}\bar q_{W'}\,d\gamma$ there for the denominator.
Apply the common kernel and enlarge to the full denominator.
Conditional Jensen for the squared density ratio and (21) give
$$
      \int (dP_W^0/dP_{W'})^2\,dP_{W'}
                              \le 1+C d_i^2/L^2.                  \tag{22}
$$
Here $c_W^2/c_{W'}=1+O(e^{-cL^2})$ is absorbed into the bound.

### Exceptional mass and constants

Freeze the complement $\mathcal F$ of all the side-$L$ interiors.
It contains $\mathcal E$. Conditional on $\mathcal F$ the
interiors are independent by the separation and the plaquette
action. Write $P_\omega$ for the conditional joint core law and
$f=dP_\omega/d\mu$. Before choosing the regularity thresholds,
fix an absolute $C_*$ in the bound
$$
                         \mathbb E\int f^3\,d\mu\le e^{C_*D}.
                                                                    \tag{23}
$$
This is [the all-value third moment (14)](WILSON_POLYNOMIAL_BOXES.md#6-joint-likelihoods-and-the-exceptional-part)
using only the [dense-box density bounds](WILSON_DENSE_BOXES.md#4-conditional-densities).
At the present scale its distance parameter can still be taken
as $\lfloor L^{1/3}\rfloor$. Indeed $1/3<10/29$ and (1) implies
this parameter is eventually below $(b/2)^{1/29}$. It exceeds
every fixed multiple of $s_i+8$ eventually and is less than
the distance to the frozen links. With $\tau=1/20$ the scaled
tuple integrand is bounded by
$e^{CD}Y_{\mathcal F}^3 e^{-(1-5\tau)\mathcal A}$
in the notation of those bounds. The third moment of their
boundary factor $Y_{\mathcal F}$ and the [open-core integral](WILSON_DENSE_BOXES.md#3-an-open-box-integral-with-one-factor-per-chord)
each cost at most $e^{CD}$. The conditional and marginal tree
factors cancel. This proves (23) with no dependence on the
thresholds in (16)–(19).

Choose a fixed $A>C_*+3$. In (17) and the true conditional
mass estimate off $\mathcal C/2$ use exponents at least
$(A+2)L^2$, increasing the constants in (16) and $K'$ as
needed. Those choices are possible since the other failures
are bounded by $e^{-cL^3}$ or $e^{-cL^4}$. There are at most
$L^2$ boxes. Define $P_\omega^0$ as the product of the retained
core subprobabilities when all boundaries are regular and zero
otherwise, and put $P_\omega^1=P_\omega-P_\omega^0$,
$f_j=dP_\omega^j/d\mu$. The union bound gives
$\mathbb E\int f_1\,d\mu\le e^{-A L^2}$. Since $0\le f_1\le f$,
Cauchy–Schwarz and (23) yield
$$
          \mathbb E\int f_1^2\,d\mu
          \le e^{-A L^2/2+C_*D/2}\le e^{-c L^2},
$$
where $D\le D_2\le L^2$. For $f_0$, multiply (22) across all
cores for two regular exterior configurations. Average the
denominator first over the regular configurations, using
convexity of the reciprocal, then enlarge it to the full
marginal. This gives
$$
          \mathbb E\int f_0^2\,d\mu
          \le \frac{e^{C D_2/L^2}}{1-e^{-A L^2}}
          \le 1+C' D_2/L^2
$$
for a nonempty record. The empty record is trivial. Apply the
$L^2$ triangle inequality, subtract one, and average down to
$\mathcal E$ by Jensen. This proves the first part of (2).

### Signed-energy fraction

By Cauchy–Schwarz the predictable variance of any centered
reading given the distant exterior is at most $C D_2/L^2$
times its ordinary variance. Discard unused cores and reflect
across a gap of $8L$ ticks, leaving at least $8L$ on the other
side. The two full records are separated by at least
$8L-4\max_i s_i\ge4L$. Condition on all links outside their
two link neighborhoods of radius $L$. The readings are
conditionally independent, and the variance bound on each
side gives the same bound on the absolute correlation.
By the [reflected transfer identity](WILSON_DENSE_BOXES.md#6-separated-copies-and-the-signed-band)
the covariance equals the integral of $e^{-8LE}$ against the
centered touching measure. The multiplier is at least
$e^{-8L\theta}$ on the claimed band, and total touching mass
is at most the ordinary variance. This proves the second part
of (2), using ordinary $L^2$ truncation for unbounded readings.

The estimate concerns a growing family of microscopic records.
It leaves open the mass gap of the unrestricted Wilson transfer
and does not control all readings on a fixed physical region.
