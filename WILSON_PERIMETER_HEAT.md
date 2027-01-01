# A perimeter heat kernel for rectangles of order b

25 December 2026 AST · Proof for review · [Static Coulomb comparison](WILSON_STATIC_COULOMB.md) · [Perimeter upper bound on the chord fluctuation](WILSON_OPEN_PATHS.md) · [Polynomial kernel inequality](WILSON_SPREAD_RECTANGLES.md)

## 1. Statement

Use the actual isotropic $SU(2)$ Wilson law of [the static comparison](WILSON_STATIC_COULOMB.md), with coupling $b$ against the half-trace, on a four-dimensional torus. Take positive integer sides $h,n$ of a coordinate rectangle. Require at least $b^{3/4}$ unused ticks in each of its two directions, and at least $b^{3/4}$ ticks in each other direction. Infinite-time stationary limits are allowed. Let $U_{h,n}$ be the holonomy, $\chi_j$ the character of dimension $d_j=j+1$, $c_j=j(j+2)$ and $G$ the three-dimensional lattice Green function in [equation (1)](WILSON_STATIC_COULOMB.md#1-result-and-normalizations).

For $b\to\infty$, $h,n\to\infty$ and $h+n=O(b)$ we obtain
$$
  \boxed{\displaystyle
     \mathbb E\,\frac{\chi_j(U_{h,n})}{d_j}
             =\exp\!\left(-c_j G(0)\frac{h+n}{b}\right)+o(1).}      \tag{1}
$$
Thus if $(h+n)/b\to t>0$, the distribution on $SU(2)$ converges, including all fixed orders of derivatives of its Haar density, to the central heat kernel with multipliers $\exp(-c_j G(0)t)$. If $t=0$ it tends weakly to the point mass at identity. At fixed width $h$ the coefficient for $n/b$ is instead $c_j(G(0)-G(h e_1))$. If $(h+n)/b\to\infty$, the law tends smoothly to Haar. For example the fundamental half-trace of a square with side $s b+o(b)$ tends to $\exp(-6G(0)s)$.

The same construction proves for the static source pair of axial separation $h\to\infty$, $h=O(b)$ in the spatial geometry above,
$$
                    b V_j(0,h e_1)\longrightarrow c_j G(0).         \tag{2}
$$
Both sides of (1) concern bare paths. The scale under study is polynomial in the Wilson coupling in lattice units. A perimeter term here does not determine a string tension at fixed $b$ as area tends to infinity.

We prove first a thin version up to width $b^{2/3}$. It permits two transverse components in the displacement. In the second step we average parallel paths of length comparable to $b$. The thin version computes the norm and overlap of this average. A transfer argument pays the cost of the remaining two sides, and local one-tick inequalities on all four sides give the reverse estimate.

## 2. Path weights near one endpoint

Fix a large integer $m$. For currents on $\mathbb Z^3$ start a unit flow at $x$ and stop on first reaching the sup sphere of radius $m$. Use the potential of a point source killed there, namely $K_m(\cdot,x)$ on the interior, zero on the boundary. The current along decreasing potential has energy $g_m=K_m(x,x)$ and $g_m\uparrow G(0)$. Decompose it into a probability distribution of simple directed paths from $x$ to the boundary by successively removing positive flows along paths. Their expected **unsigned** edge counts have squared sum $g_m$, since no edge is used both ways. The exit measure has largest atom at most $C/m^2$. Indeed a boundary edge current is the killed Green value at its interior endpoint. Bound by killing just at that coordinate plane. The image formula there is the difference between the unrestricted Green values from a point and its reflection. By reflection symmetry it is a difference over two lattice units at distance at least $m-1$ from the source. The first difference bound $C(1+|z|)^{-2}$ follows by a smooth dyadic partition of the Fourier integral (1) of the static comparison. On scale $u$ the first difference contributes at most $C_N u^2(1+u|z|)^{-N}$ by integration by parts. Sum the scales. The half-space formula also follows by reflecting the walk after its first hit.

Let $w=2^k m$ be large compared with $m$. Continue from the exit to independent random anchors with each coordinate uniform in $[d,2d)$ relative to $x$, for $d=2m,4m,\ldots,w/2$. Join by coordinate paths. On leaving the exit face change its normal coordinate first, assigning edge or corner points to one incident face. For the other moves any fixed order suffices. One may reflect the first coordinate to move in the opposite axial direction.

The added paths have the following bounds for $p_l$, the mean number of uses of an unoriented edge. A stage of scale $d$ has length at most $C d$ and maximum $p_l\le C/d^2$. The two coordinates held fixed on each leg have joint atoms bounded by $C/d^2$. On the first leg this is the exit estimate after splitting by the six faces. On later legs of the first stage use also that a remaining single exit coordinate has subprobability atoms $O(1/m)$ on its face. Thus by the triangle inequality in $\ell^2$ the total added load has norm at most $C/\sqrt m$. Individual words have bounded multiplicity independent of $m,w$, by the successive increasing coordinate ranges and simplicity of the initial path.

Two continuations will be useful.

* For endpoints whose maximum coordinate displacement is $H$ choose $w\asymp H$ and caps of this form at both ends. Join their last independent anchors by coordinate legs of length $O(H)$. This costs at most $C/\sqrt H$ in additional load norm. We need $H\to\infty$ with $m$ fixed.
* For opposite endpoints $x=0$, $y=h e_1$ with $h>8w$, take opposite axial signs. Take the **same** two independent uniform transverse offsets $u\in[w,2w)^2$ at both ends, independent of all anchor choices. From the last anchors move along the two transverse axes and then the axial one, arriving at $(2w,u)$ and $(h-2w,u)$. The last legs cost at most $C/\sqrt w$ in load norm by the same two-coordinate estimate. Join by a straight line of load norm at most $\sqrt h/w$.

Call the two initial stopped paths the endpoint parts and all subsequent occurrences the remaining parts. Count them separately even if they share a link. In the second construction the remaining load norm is bounded by $C/\sqrt m+\sqrt h/w$, and in the first by $C/\sqrt m$.

## 3. The derivative budget including high orders

For the resulting path law let $A$ be its average of $D_j(U_{\rm path})$, with polynomial extension [(10) there](WILSON_STATIC_COULOMB.md#5-paths-approximating-the-optimal-current). We write $P$ for the requested unaveraged path matrix, and $w_l(A)$ for its two-time pairing as defined for $A$ in that note. Use coordinates of the transverse slice to the tick. Suppose lengths are bounded by $L\le C b$ and multiplicities by an absolute constant. In both constructions this holds for large $b$ at fixed $m$ when the separation is $O(b)$.

We record explicitly the derivative estimate for terms with at least one hit on a remaining part. Put $p_l$ for the mean unoriented load of those parts only. In an order-$k$ derivative of a word, resolve each hit into its occurrence, using the product rule. For prescribed slot-coordinate indices, at most $C_j^k$ terms with bounded factors occur, with the constant allowing the bounded multiplicity and polynomial extension. Flag one of the $k$ positions required to hit a remaining occurrence, and prescribe its slot $l$. The expected absolute bound at each such list is at most $C_j^k p_l$, while its sum over the other indices and coordinate at $l$ is at most $C_j^k L^{k-1}p_l$. For the sum count the available slots separately in each word. Assign each term to its first such flag. Multiplying the two bounds, then summing in $l$ and applying Cauchy over flag positions, gives
$$
 \sum_{k\ge1}\frac{b^{1-k}}{k!}
 \left\|\text{order-}k\text{ derivative terms with a remaining hit}
                          \right\|_{\rm HS}^2
      \ \le\ \sum_{k\ge1}\frac{C_j^k k^2}{k!}
          (L/b)^{k-1}\sum_l p_l^2 \ \le\ C_{j,C}\sum_l p_l^2.       \tag{3}
$$
Here the squared Hilbert–Schmidt norm sums all ambient indices and uses normalized trace on the matrix. This bound holds pointwise on unit links. Terms with hits only on endpoint parts and $k\ge2$ cost $o_m(1)$ in this sum because those parts have bounded length at fixed $m$. Subscripts on $o_m$ indicate a limit with $m$ held fixed.

For the first derivative on the endpoint parts we will have
$$
   \mathbb E\|\text{endpoint derivative}\|_{\rm HS}^2
                   =2g_m c_j w_0(A)+o_m(1).                        \tag{4}
$$
Here are the needed path comparisons to justify the factor $w_0(A)$. In the first construction use $H\le C b^{2/3}$, and compare every word with one fixed coordinate path. In the second take $w\asymp b^{3/5}$, and compare each word to a path with the same central displacement $u$ but with simple transverse connections at $x,y$ and its straight line extended to full length. These comparisons cost $o_m(1)$ in chord $L^2$, uniformly in the choices. Indeed in a box of side $d=O(b^{2/3})$ any two such small end paths differ by rearranging $O_m(1+\log b)$ coordinate legs on each path. Interchange adjacent perpendicular legs at most $O_m((1+\log b)^2)$ times, collecting legs by coordinate and cancelling opposite steps. The intermediate path stays within $O_m(d)$ by its total length. Each interchange costs at most $C\sqrt{d\log(2d)/b}$ in $L^2$ by [the open-line bound (1)](WILSON_OPEN_PATHS.md#1-result), since the small boxes fit in all directions. Multiplication by the unaltered parts preserves chord and $D_j$ is Lipschitz for fixed $j$. Only the small end portions are rearranged in the second construction.

Choose tree gauges independently in the two fixed, disjoint endpoint cubes. Their links tend to identity by the static comparison, and the ambient derivative norms are unchanged. Differentiating an endpoint occurrence amounts up to $o_m(1)$ in $L^2$ to a signed generator times the whole word on the left for the first end, or on the right at the last end. The radial derivative at identity vanishes. In the first construction the word can be replaced by the fixed comparison path. In the second use the comparison path at $u$, independent of the initial endpoint paths in the path sampling. Thus after path averaging the generator multiplies the signed mean flow on that edge times $A$, up to $o_m(1)$. Summing the three color directions gives $c_j$ times the matrix norm squared, proving (4).

Applying the Gaussian inequality to the one-tick difference, with triangle in the square-sum norm in (3) and (4), gives
$$
 \sqrt{2b(w_0(A)-w_1(A))}
       \ \le\ \sqrt{2g_m c_j w_0(A)}
                        +C_{j,C}\|p\|_2+o_m(1).                   \tag{5}
$$
The constants on $\|p\|_2$ are independent of $m$. At fixed $m$ the length upper bound $C b$ can use the same $C$ for all sufficiently large $b$, and the multiplicity bound is uniform.

## 4. The thin comparison and the two static energies

For any transverse displacement with $H\to\infty$, $H\le C b^{2/3}$, take the first construction and $P$ the coordinate path in any fixed order. Its two-time comparison at $n/b\to t$ gives
$$
                    w_n(P)\longrightarrow e^{-a t},\qquad
                         a=c_j G(0).                              \tag{6}
$$
Indeed $w_0(A)=1+o_m(1)$ and $\|A-P\|_{L^2}=o_m(1)$. Use (5), then Jensen [(9) of the static comparison](WILSON_STATIC_COULOMB.md#5-paths-approximating-the-optimal-current) for the lower limit. The replacement costs $o_m(1)$ by unitarity and Cauchy at the two endpoints. Send $m\to\infty$. For the upper limit use the conditional estimate [(7) there](WILSON_STATIC_COULOMB.md#4-the-finite-time-upper-estimate). This proves (6) on finite tori and in the stationary vacuum. Only the margins for the two sources and their comparison paths were needed, so the same conclusion holds with arbitrary translations. In the vacuum the Rayleigh inequality also gives the upper limit in (2) in this range.

For $b^{2/3}<h\le C b$ take the second construction with $w=2^k m\asymp b^{3/5}$. Pass to a subsequence with $h/b\to s$, allowing $s=0$. We claim, for the straight matrix $P$ of length $h$ and each fixed $m$,
$$
      w_0(A)\ \longrightarrow q=e^{-a s},\qquad
                   \mathbb E\langle A,P\rangle\longrightarrow q .  \tag{7}
$$
For the second assertion use the comparison paths of §3 at the sampled offsets $u$. Their overlap with $P$ is the Wilson loop in (6) with **clock along the length $h$**, and transverse displacement $u$. For the first assertion use two independent sampled offsets $u,v$. The connections between their endpoints through the original anchor can be replaced by direct coordinate paths by the same small-box argument. Apply (6) at transverse displacement $v-u$, which goes to infinity in probability and is $O(b^{3/5})$. The convergence is uniform on displacements beyond any lower cutoff tending slowly to infinity, by the sequential statement of (6), and the integrands are bounded. The use of the rotated clock is on finite periodic lattices with the stated margins. For the vacuum first take arbitrarily long finite periods for each $b$ and pass to the stationary limit, or choose a diagonal sequence approximating the finitely many tests at that $b$.

As $q>0$ and $\sqrt h/w=o(1)$, (5) gives
$$
       \limsup_{m\to\infty}\limsup_{b\to\infty}
                  b\big(1-w_1(A)/w_0(A)\big)\le a .               \tag{8}
$$
The vacuum Rayleigh inequality and the lower bound for static energy in the static comparison give (2). For the finite-time application choose $m=m(b)$ tending to infinity sufficiently slowly that (7) holds and the limsup in (8) is at most $a$ on the sequence. This is just a diagonal choice of the path average in the proof.

## 5. Recovering the straight rectangle from the average

Assume $n/b\to t$, $n<p$ for clock period $p$. Use the large-$h$ case of §4, since the other case of (1) follows from (6). The upper estimate for $A$ in the static comparison and (8) with Jensen imply
$$
         w_l(A)=w_0(A)e^{-a l/b}+o(1)
                   \quad\text{for }l=n,\ \lceil n/2\rceil,\
                                  2\lceil n/2\rceil .
$$
Use the joint matrix coefficients in [(8) there](WILSON_STATIC_COULOMB.md#5-paths-approximating-the-optimal-current) for $P,A$, so they are two vectors $v_P,v_A$ with the same positive diagonal multiplier $s'$ (a ratio of transfer eigenvalues). Thus $w_l(A)=\|(s')^{l/2}v_A\|^2$ and $\langle v_A,v_P\rangle=\mathbb E\langle A,P\rangle$. At $d=\lceil n/2\rceil$ the stated estimates give
$$
         \|(s')^d v_A-e^{-a t/2}v_A\|^2
              =w_{2d}(A)-2 e^{-a t/2}w_d(A)+e^{-a t}w_0(A)=o(1).
$$
Cauchy now yields
$$
    w_n(P) w_{2d-n}(A)\ge
           |\langle (s')^d v_A,v_P\rangle|^2
                     \longrightarrow e^{-a t}q^2.
$$
Here $w_{2d-n}(A)\to q$ for either parity. Since $w_0(P)=1$, the error from the vector approximation tends to zero. We obtain the lower limit $e^{-a t}q=e^{-a(s+t)}$. This use of a second moment works even though $s'$ need not be bounded by one on a finite ring.

## 6. An upper estimate on all four sides

We give the matching bound without applying any area or independence approximation. For each of the four sides omit $4m+8$ ticks at each end. For every remaining edge integrate the links **parallel to it on the same tick** at transverse sup distance less than $m$. Keep all other links fixed. Take $b$ large at fixed $m$, so opposite tubes are separated. Different ticks of one orientation share no plaquette between their integrated links. Near the corners the omissions make the tubes of different orientations disjoint even after adding one layer of incident plaquettes. Thus the conditional integral factors into separate spin laws, one per retained tick.

On each tick use the score argument of [the static comparison, §2](WILSON_STATIC_COULOMB.md#2-a-conditional-spin-estimate-with-the-sharp-constant) on just that cube $S$ with outside spin links fixed. Every term touching $S$ is present. Only one central charge occurs in the conditional matrix, with $K_{xx}=g_m$. The conditional mean of its single $D_j(U_l)$ has operator norm at most
$$
                  (1+c_j g_m/(b(1+C_m b^{-1/4})))^{-1/2}
$$
except on an outside event of probability $o_m(1)$. The proof uses the same fixed-cube tree gauge and conditional Jensen on the plaquettes, valid also with the boundary fixed in this conditional integral. The estimate is in probability over this boundary, never a supremum over it. Reverse orientations take the adjoint. All unintegrated path matrices have norm one. Take the product of the conditional means in the original order and bound the normalized trace by the product of their norms. Replacing a good bound by one costs $O_m(1/b)$ per bad tick. In expectation this costs $o_m(1)$ over $2(h+n)-O(m)$ retained ticks. Letting $m\to\infty$ gives
$$
            \limsup w_n(P)\le \exp(-c_j G(0)(s+t)).
$$
Together with §5 this proves (1) by subsequences. In particular even if $t=0$ with both sides diverging, the conclusion keeps the term coming from $s$.

## 7. From characters to the heat law

Condition on every link off one straight side of length $L=\max(h,n)$. Its $L$ links are conditionally independent as no two lie on a common elementary face. Each has a density proportional to $\exp(r\operatorname{Re}(g Q^{-1}))$ with $0\le r\le 6b$, so the conditional Fourier matrices are unitaries times $I_{j+1}(r)/I_1(r)$, using the continuous convention at zero. This identity follows by the $SU(2)$ class integral and integration by parts. For $\nu\ge1$, the ratio $R_\nu=I_{\nu+1}(r)/I_\nu(r)$ is bounded by
$$
       \sqrt{1+((\nu+1/2)/r)^2}-(\nu+1/2)/r.
$$
Indeed by the power series it starts below that increasing root at zero, and its derivative $1-R_\nu^2-(2\nu+1)R_\nu/r$ vanishes at the root. Hence for $b\ge1$ the normalized character expectation in absolute value is bounded by
$$
                    \exp(-c j L/b)
$$
for an absolute $c>0$, multiplying the $j$ ratios on each of the $L$ links. For $L/b$ bounded below the resulting series with coefficients $d_j\,\mathbb E\chi_j/d_j$ in front of $\chi_j$ converges uniformly with any fixed number of derivatives, since a derivative of order $k$ costs at most $C_k d_j (1+j)^k$ by the tensor representation. The distribution is central by vertex gauge invariance. Orthogonality and density identify its density and give the asserted convergence. For $L/b\to\infty$ only the trivial character survives. At zero limiting heat time use character convergence and compactness.

## 8. Checks and extension

The [static checks](scripts/wilson_static_coulomb.py) include a class-integral test of the limiting kernel for four times. The [record](data/wilson_static_coulomb.json) gives the prediction $0.2195037287473$ for the limiting half-trace at $s=1$. The [joint law on a finite grid](WILSON_HEAT_GRID.md) uses just the fundamental case of (1) to identify the conditional color fluctuations of individual sides.
