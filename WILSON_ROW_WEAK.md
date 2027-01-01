# A larger weak interval from two spatial dipoles

1 January 2027 · Analytic proof for review · [The row comparison](WILSON_CYLINDER_ROW.md) · [Repeated weak steps](WILSON_CYLINDER_REPEATS.md) · [Static Coulomb estimate](WILSON_STATIC_COULOMB.md) · [End calculations](WILSON_SEAM_ENDPOINTS.md)

## 1. A single marked step

Use the [row comparison, §§1–2](WILSON_CYLINDER_ROW.md#1-two-choices-of-clocks), with the defining $SU(2)$ action, probability Haar, all sectors, $L=PD$ even and $b\asymp\log D$ at each fixed physical period $P$ divisible by four. Keep the entire first temporal orientation at $b$. On **one tick** per $s=2D$ ticks set the other two temporal orientations to $u$. All remaining faces have coefficient $b$. Write $Z_j(u)$ for the ordinary integral on a ring of $j$ such blocks. Put $q=P/2$ and
$$
       \Delta(u)=\log Z_q(u)-2\log Z_{q+1}(u)+\log Z_{q+2}(u).
$$
Here is an unconditional improvement of the cutoff for this modified endpoint. Throughout $0\le v\le L^{-3/2}$,
$$
 \boxed{\displaystyle
    0\le B(v):=2\log Z_1(v)-\log Z_2(v)
       \le C L^3 v^2 b^{1/4}\log^3(2b)+ C L^6 v^4+O(L^{-10}).}     \tag{1}
$$
The constants are absolute on late meshes at each fixed $P$. In particular for any $0<\epsilon<1$ one can take
$$
     0\le v\le c_\epsilon L^{-3/2} b^{-1/8}\log^{-3/2}(2b)
                 \quad\Longrightarrow\quad
                  0\le\Delta(v)\le 2\epsilon^q .                   \tag{2}
$$
This improves the factor $b^{-1/2}$ for one step. It uses cancellation of the leading response in the true laws of one and two blocks. It gives no power saving in $L$ and does not estimate the integral back to $b$.

Indeed the traces are those of the positive semidefinite operator $U=T^{(s-1)/2}S_{(b,v,v)}T^{(s-1)/2}$ of the row comparison, including the first trace by cyclicity of Hilbert–Schmidt products for $s\ge3$. For eigenvalues $\lambda_i$ in decreasing order, $\lambda_0/\sum\lambda_i\ge\sum\lambda_i^2/(\sum\lambda_i)^2=e^{-B}$. Hence $\sum_{i>0}\lambda_i/\lambda_0\le e^B-1$. If this is at most $\epsilon$, removing $\lambda_0^j$ from the traces gives (2) by dropping the negative middle log and bounding the two tails. Nonnegativity follows from Cauchy–Schwarz. At $u=0$ the independent twisted rings of [the row comparison, §5.1](WILSON_CYLINDER_ROW.md#51-conditional-one-dimensional-rings) give $B(0)=O(L^{-10})$ by comparison to the rank-one deleted step. The ring error $H_{L/2}$ there is smaller than every inverse power of $L$.

## 2. What must cancel

Use the original first spatial axis as the **long direction**. Write $m$ for the mean scalar part of a unit quaternion tilted by $b$ along identity, and $\rho=m^2$. Thus $1-\rho\asymp b^{-1}$ by the elementary bounds in the row comparison. At the two sides of a marked tick let $W_k^-,W_k^+$ be the half-traces of matching spatial rectangles of length $k$ in the long direction and width one in the second spatial direction. Set
$$
     K=L/2-1,\qquad
     R_j(u)=\sum_{k=0}^K \rho^k\,\mathbb E_{j,u} W_k^- W_k^+,
     \qquad W_0^\pm=1 .
$$
We show, for a constant $d_*$ independent of the geometry and $j=1,2$,
$$
     R_j(u)=\frac1{1-\rho+3\rho d_*/b}
                          +O\big(b^{1/4}\log^3(2b)\big)             \tag{3}
$$
uniformly for $0\le u\le L^{-3/2}$. It is essential that this holds also under the **tilted** laws.

Here are details connecting (3) to (1). Given the adjacent spatial arrays, at zero transverse coupling the connector spins on a marked tick are independent twisted rings in the long direction. Write $A_e$ for the sum of the $L$ transverse half-traces at a given edge $e$ of the transverse square torus, and $Y=\sum_e A_e$. Omitting the constant price term, put $F(z)=\log\mathbb E_0 e^{zY}$ in these conditional variables. Uniformly at $0\le u\le L^{-3/2}$,
$$
                     F'(u)=u\mathbb E_0 Y^2+O(L^6u^3).              \tag{4}
$$
For clarity, the variables $A_e$ have dependency graph of bounded degree by shared rings, and $|A_e|\le L$. The log is analytic and bounded by $CL^2$ on $|z|\le c/L$. To see it, expand the product with factors $1+(e^{z A_e}-1)$. Connected occupied sets of size $r$ have weights bounded by $(2c)^r$, factoring over components. For the partition on any induced subgraph, the ratio to deletion of one vertex differs from one by at most $1/2$ inductively. Indeed sum the component containing the vertex, of which at size $r$ there are at most $(4d)^r$ choices by ordered spanning trees for closed degree bound $d$. Deleting its closed neighborhood costs at most $2^{dr}$ via the smaller ratios. Choose $c$ with $\sum_{r\ge1}(4d\cdot2c\cdot2^d)^r\le1/2$. Summing analytic logs proves the bound. Negating the spins on one parity of rings makes $F$ even. Cauchy's coefficient bound gives (4).

Different edges have zero cross moment by ring negation. In $A_e^2$ two positions at short distance $k$ give the product moment
$$
                   \frac{\rho^k}{4}W_k^- W_k^++O(H_{L/2}).
$$
Indeed rotate away the twists on each short arc and replace the longer arc kernel by one, at the stated cost by [the conditional ring calculation](WILSON_CYLINDER_ROW.md#51-conditional-one-dimensional-rings). The endpoint moment matrix on each short arc is $m^k I_4/4$ in those frames. Contracting gives $\rho^k/16$ times the real trace of the relative orthogonal map. The latter acts by left and inverse right multiplication by the two holonomies, so its trace is $4W_k^-W_k^+$ by summing on the quaternion basis. This includes $k=0$. Opposite positions at $L/2$ cost less than any power after summation. Consequently
$$
 \mathbb E_{j,u}\mathbb E_0Y^2
         =\frac{2L^3}{4}(2 R_j(u)-1)+O(L^{-10}).
$$
The outer expectation uses the actual adjacent arrays. Differentiating $\log Z_j$ gives $j$ times the corresponding mean of (4), plus a common linear-in-$j$ scalar derivative for the price convention. Thus (3) integrated in $2\log Z_1-\log Z_2$ yields (1).

## 3. A current on the free half-space

Use the three transverse coordinates to the long direction, two spatial coordinates and the original time directed inward from a marked boundary. Write $\mathcal H=\mathbb Z^2\times\mathbb N_0$ and $x=(0,0,0)$, $y=(1,0,0)$. Use graph Laplacians with unit edge weights. Let $f$ solve $\mathcal L f=\delta_x-\delta_y$ decaying at infinity with the free edge convention at depth zero, and put $d_*=f(x)-f(y)$. This is the infinite unit current energy. We record the quantitative approximations needed below, with $M=\lfloor b^{1/4}\rfloor$.

Use the box
$$
       \Lambda=[-M,M+1]\times[-M,M]\times[0,M]
$$
with integer coordinates and **free** faces. Let $i$ be the minimizing unit current from $x$ to $y$ there, extended by zero. Let $f_M$ be $f$ cut off to zero before the outer faces, equal to $f$ within distance $M/3$ of the pair and with a multiplier symmetric in the midplane between $x,y$, changing by $O(1/M)$ per edge. Write $\nabla$ for differences and $r$ for one plus distance to the pair. Then
$$
 \begin{split}
   f_M(x)=-f_M(y)=d_*/2,\qquad
   |f_M|\le C r^{-2},\qquad |\nabla f|\le C r^{-3},\\
   \|\nabla f_M\|_2^2=d_*+O(M^{-3}),\qquad
   \|i\|_2^2=d_*+O(M^{-3}),\qquad \|i\|_1\le C\log(2M).             \tag{5}
 \end{split}
$$
To verify this, use the full three-dimensional Green function with source and its mirror in depth $-1/2$, subtracting the pair for $y$. First and second differences of the Green function are bounded by $Cr^{-2}$ and $Cr^{-3}$. For example divide the Fourier symbol $[4\sum \sin^2(k_i/2)]^{-1}$ into smooth dyadic annuli of radius $s$. With $a$ differences the inverse transform of one annulus is bounded by $C_N s^{1+a}(1+s r)^{-N}$ by scaling and integration by parts, and summation gives the stated decay. Reflection gives exactly the free equation. Summation by parts gives $\|\nabla f\|_2^2=d_*>0$ and the cutoff costs $O(M^{-3})$. For the free current, multiply $\nabla f$ by a similar edge cutoff. The divergence error has total zero, support in the outer shell, pointwise size $O(M^{-4})$. Correct it inside the box at squared cost $O(M^2\cdot M^3 M^{-8})$ by solving the free Laplacian on mean-zero functions. Its first positive eigenvalue is at least $c/M^2$ by the interval Poincaré inequality in each coordinate. The corrected current differs from $\nabla f$ in squared norm by $O(M^{-3})$. The difference is orthogonal to $\nabla f$ by its zero divergence, first pairing against finitely supported cutoffs of $f$. Minimality gives the same squared distance for $i$, and Cauchy–Schwarz on the finite box now gives the last estimate in (5).

We also need a path decomposition of $i$ with lengths at most $CM$. Here are details because a volume bound on the lengths loses powers. Orient the flow downhill in the minimizing potential. Its positive edges have no directed cycles, so successive path removal gives a probability law of simple paths with edge use probabilities $|i_e|$. The potential is odd in the plane between $x,y$. On the $x$ half write $a$ for distance from the plane in integer layers starting at zero, $l$ for absolute second coordinate and $h$ for depth. The potential there is positive and of the form
$$
                   v(a,l,h)=\int_0^\infty p_a(t) q_l(t) r_h(t)\,dt .
$$
The factors are continuous-time nearest-neighbor heat kernels from zero on the three intervals. The first has extra killing of rate two at zero by odd reflection. The second uses the per-vertex value of the symmetric kernel from the center of $[-M,M]$. The third is the free interval kernel. This follows by the product semigroup and integration of the heat equation with the point source. Both $q_l,r_h$ decrease with distance for fixed time, since consecutive differences solve a linear system with nonnegative off-diagonal entries and nonnegative initial data. Thus the flow moves only outward in $l,h$ on the $x$ half.

For each factor the ratio of the value at the next site to the value at the current site increases weakly with $t>0$. Indeed its vector solves a tridiagonal system with nonnegative off-diagonals, also for per-vertex symmetric values. Every ordered two-by-two minor of the semigroup is nonnegative. On exterior squares the generator still has nonnegative off-diagonals, since a one-step move cannot pass the other site. Compare the column evolved from the point at zero for time $t$ to the column evolved for the same time from its positive distribution at an earlier delay. Expanding in ordered columns proves the ratio claim. Hence $v(a+1,l,h)/v(a,l,h)$ is nondecreasing in $l,h$, by viewing it as an average of $p_{a+1}/p_a$ reweighted by an increasing function of time. Once the flow crosses a first-coordinate bond toward the plane, it can never cross that layer outward again. Each layer is crossed at most twice. The mirrored argument after crossing the midplane follows by reversing the path. This proves the length bound, including the single crossing between the halves.

Finally $d_*<1/2$. The direct edge and the three disjoint detours of length three in the half-space have joint resistance $1/2$. Diverting a small part of a nonzero detour-edge current onto a fresh three-edge bypass strictly reduces the energy. For example bypass the middle edge of the positive second-coordinate detour by going one unit farther in that coordinate.

## 4. Lower estimate in (3)

Use the long direction as transfer time of period $L$. The action is translation invariant along it. The two endpoints of the chosen marked tick give disjoint copies of $\Lambda$ on their inward sides, since $s\gg M$. A transverse path from $x$ to $y$ at each copy transforms by the two corresponding endpoint groups. Use the tensor product of the two real quaternion spaces with their Euclidean inner products. Let $P_0$ be the tensor of the two direct links. Let $A$ be the average tensor using independent paths from §3 on the two copies.

For such an equivariant reading $F$ write $w_k(F)$ for the pairing between the two long-direction slices $k$ ticks apart, transporting the four endpoints by the actual intervening long links. In particular $w_k(P_0)=\mathbb E_{j,u} W_k^-W_k^+$. We use two basic facts.

* The pairings have a common spectral representation $w_k(F)=\langle v_F,\xi^k v_F\rangle$ for $0\le k\le L-1$, with $\xi\ge0$ and $v_F$ linear in $F$. At zero the pairing is the true marginal $L^2$ inner product. Indeed use [the charged transfer calculation, §5](WILSON_STATIC_COULOMB.md#5-paths-approximating-the-optimal-current) with the tensor of the endpoint actions. The unprojected transverse transfer is the product of positive Gaussian link kernels with the transverse half weights. Projecting onto invariant scalars or equivariant tensors commutes with the respective transfer. For ordinary eigenvalues $\lambda_i>0$ and charged ones $\sigma_j\ge0$, the multiplier is $\sigma_j/\lambda_i$ and the vector is the matrix of multiplication by $F$ between these bases, weighted in column $i$ by $\lambda_i^{L/2}/\sqrt{\operatorname{Tr}T_{\rm long}^L}$. All crossing coefficients along this axis are positive, including the full-strength marked orientation. The trace calculation uses only a positive remaining ordinary length.
* For any polynomial extension in the strong transverse links,
$$
  2b(w_0(F)-w_1(F))
       \le\sum_{k\ge1}\frac{b^{1-k}}{k!}\mathbb E\|D^k F\|_{\rm HS}^2 .
                                                                    \tag{6}
$$
This is the [one-tick Gaussian inequality (4)](WILSON_SPREAD_RECTANGLES.md#2-a-gaussian-inequality-including-higher-derivatives) applied componentwise after gauging one long tick to identity. The other factors form a positive semidefinite kernel as in [the variable-coefficient proof](WILSON_SLICE_CURVATURE.md#2-a-sign-in-the-even-moments-of-a-kernel).

Extend a link $U$ by $(3-|U|^2)U/2$, killing the radial derivative at unit norm. A given edge occurs at most once per tensor word. The first derivative there has Hilbert–Schmidt norm $\sqrt3$ on a word using it. By the triangle inequality the squared norm after averaging is at most $3|i_e|^2$. For order $k\ge2$ the sum of squared derivative norms is bounded by $C^k M^{k-1}\sum_e |i_e|^2$. Indeed fix the first differentiated link. Each specified list of coordinate derivatives has norm bounded by $C^k$ times its use probability, while the sum of the bounds over lists with that first link is at most $C^k M^{k-1}$ times this probability, by the path length bound and product rule. Summing (6) over both boxes gives
$$
             b(w_0(A)-w_1(A))\le 3d_*+C(M^{-3}+M/b).              \tag{7}
$$

The averaged paths satisfy
$$
       \langle v_A,v_{P_0}\rangle\ge
                     1-C M\log^3(2M)/b,\qquad w_0(A)\le1 .         \tag{8}
$$
For a path of length $l$ in one box its product differs from the direct link in $L^2$ chord norm by $C l\log(2l)/\sqrt b$. To see this, recursively halve each path, replacing a segment by the coordinate path joining its endpoints in fixed axis order. Merging two such paths at a node of length $r$ costs a bounded number of coordinate rectangles with sides at most $r$, by commuting legs and cancelling inverse steps. These stay in the box since each coordinate stays in the interval spanned by the start, middle and end coordinates. The squared chord cost of each is at most $C r^2/b$. Indeed choose a spatial side as transfer direction, use (6) for the opposite transverse word of length at most $r$ to get a one-step cost at most $C r/b$ by the product rule, and the spectral inequality $\xi^n\ge1+n(\xi-1)$ for the number $n\le r$ of steps. This argument also applies to the original temporal legs, which stay wholly on the strong side of the seam. If some unused crossing coefficients are zero, apply the argument first at positive $u$ and pass to zero by continuity. Summing the chord costs at each tree depth gives the claimed path bound. Now $\mathbb E_{\rm path} l=\|i\|_1\le C\log(2M)$ and $l\le CM$. Average the squared chord bound and use the tensor triangle inequality and unit norms to obtain (8).

Put $J(t)=\sum_{k=0}^K t^k$. For $t\ge0$ one has
$$
          J(t)^{-1}=1-t+t^{K+1}/J(t)
                   \le1-t+\frac{1+t^{K+1}}{K+1}.
$$
For $t\le1$ use $J(t)\ge(K+1)t^K$, for $t\ge1$ use $J(t)\ge K+1$. By Cauchy–Schwarz, (7), (8), and $w_{K+1}(A)\le1$ by unitary transport,
$$
 \begin{split}
 R_j(u)&\ge\frac{|\langle v_{P_0},v_A\rangle|^2}
                  {\langle v_A,J(\rho\xi)^{-1}v_A\rangle}\\
 &\ge\frac{(1-C M\log^3(2M)/b)^2}
     {1-\rho+\rho [3d_*+C(M^{-3}+M/b)]/b+2/(K+1)} .
 \end{split}
$$
Since $1-\rho\asymp b^{-1}$, this is the lower half of (3). In particular no bound $\xi\le1$ on the finite ring was used.

## 5. Upper estimate in (3)

### Removing only a local set of connector rings

For a fixed $k\le K$, retain as integration variables the links parallel to the long direction on its $k$ ticks in the two boxes $\Lambda$. At the chosen seam take the entire connector rings at all transverse spatial positions above the footprints of these boxes. There are $O(M^2)$ such rings. Condition on everything else and integrate out these connectors. In this section these are the original time links crossing the seam, distinct from the retained long links.

Dropping their incident weak transverse interactions changes the exponent up to constants by at most $CM^2 L u$. The strong seam plaquettes along these rings then integrate to a constant times a factor in $\exp(\pm C M^2 H_L)$ uniformly in the remaining fields. This is exactly the twisted-ring bound of §1. Thus the marginal on all other links differs in total variation by at most
$$
                   \eta=C M^2(Lu+H_L)
$$
from the ordinary law omitting all seam interactions touching those connector rings. This follows by the two pointwise bounds before normalization. In particular $\eta$ times any fixed power of $b$ vanishes. No modification occurs on the interior side of either box.

Use this latter law for the upper bound, paying $O(\eta)$ for the rectangle product. Conditional on all links except the retained long links, these factor independently across ticks and across the two boxes. Indeed no plaquette involves parallel edges from distinct long ticks, and the only direct coupling of the boxes was removed. Within one box and tick their joint conditional density has log, up to constants,
$$
       b\sum_{e=ij}\operatorname{Re} U_e,\qquad
                    U_e=q_i Y_e q_j^{-1} X_e^{-1}.                \tag{9}
$$
Here $q_i$ are the long links, $X,Y$ the transverse arrays before and after, and the sum is over all half-space edges touching the box, with exterior $q$ fixed. There is no edge into the missing half-space at depth zero. We need a bound on the conditional mean operator
$$
                  \mathcal M A_0=\mathbb E_{\rm cond}
                                      q_x A_0 q_y^{-1}
$$
acting on one quaternion. In the next calculation $A_0$ is an arbitrary unit quaternion, unrelated to the averaged path.

### Two score tests

In the starting slice $X$ use coordinate tree gauge rooted at $x$, with the depth coordinate last. In particular the link $xy$ becomes identity. For edges touching the supports used below, in expectation in the omitted-ring law,
$$
          \mathbb E|1-X_e|^2\le C r/b+C\eta,\qquad
          \mathbb E|1-U_e|^2\le C/b+C\eta .                        \tag{10}
$$
For $X$ this notation denotes the gauged link. Depth links are on the tree. Each other gauged link closes a one-step strip swept over a suffix of the coordinate path, of length $O(r)$, in a spatial transfer direction. The argument for (8) gives the bound in the original law. The second bound follows from the same one-step estimate on a single link. Transfer both bounds by total variation after the connector integration, since the squared chords are bounded and use no omitted link. The starting gauge changes the operator by orthogonal maps without changing its norm.

Take profiles $F=f_M$ and $G=\mathbf1_{\{x,y\}}$ on the half-space. Their gradient inner product is zero by reflection, their squared energies are $d_*+O(M^{-3})$ and $8$. For real three-vectors $a,c$, identified with imaginary quaternions, vary $q_i$ by left multiplication by $\exp(t h_i)$, $h_i=F_i a+G_i c$. Write $\sigma_{a,c}$ for the derivative of (9). By Haar integration by parts it is centered and its conditional second moment equals the conditional mean negative second derivative. We claim there are nonnegative exterior-measurable $E,J_0$, independent of $a,c$, with
$$
 \begin{split}
 b^{-1}\mathbb E_{\rm cond}\sigma_{a,c}^2
  &\le(d_*+E)|a|^2+(8+E)|c|^2+2J_0|a||c|,\\
                    \mathbb E(E+J_0^2)&\le C\log(2M)/b+C M^{-3}+C\eta .
                                                                    \tag{11}
 \end{split}
$$
Indeed write $h'_j=\operatorname{Ad}(X_e) h_j$. The negative second derivative on one edge divided by $b$ is
$$
       |h_i-h'_j|^2\operatorname{Re}U_e
                     -2\operatorname{Re}\big((h_i\times h'_j)U_e\big).
$$
For one profile alone the two original vectors are collinear. The upper error over the ordinary squared gradient is at most
$$
     C |F_i F_j||a|^2
           \big(|1-X_e|^2+|1-U_e|^2\big)
$$
and likewise for $G,c$. This uses $1-\langle l,\operatorname{Ad}(X_e)l\rangle
=\tfrac12|l-\operatorname{Ad}(X_e)l|^2$ for a unit $l$, and the cross term costs the product of the two chords. Summing the conditional means of these errors gives the stated $E$ by (5), (10), since $\sum_e r|F_iF_j|\le C\log(2M)$. For the mixed term only a bounded number of edges meet $G$. The difference from the ordinary mixed gradient is bounded by $C|a||c|(|1-X_e|+|1-U_e|)$ on them, by the displayed Hessian. Conditional Jensen and (10) give the bound on $J_0^2$. This proves (11).

Let $B_0=\mathcal M A_0$ and use $I_\alpha$ for the three imaginary quaternion units. Integration by parts pairs $q_x A_0 q_y^{-1}-B_0$ against each of the six scores to give, up to a common sign, the following quaternion vectors
$$
    D_\alpha=\frac{d_*}{2}(I_\alpha B_0+B_0 I_\alpha),\qquad
    C_\alpha=I_\alpha B_0-B_0 I_\alpha .
$$
In particular, writing $B_0=s_0+z_0$ into scalar and imaginary parts,
$$
    \sum |D_\alpha|^2=d_*^2(3s_0^2+|z_0|^2),\qquad
    \sum |C_\alpha|^2=8|z_0|^2.
$$
Use the squared norm inequality $\mathbb E|V|^2\ge2\mathbb E\langle V,H\rangle-\mathbb E|H|^2$ for the centered quaternion $V$ just paired. Choose $H$ as the signed sum of the six scores with coefficients $D_\alpha/(bd_*)$ and $C_\alpha/(8b)$, matching the sign of the pairings. Apply (11) coordinatewise. This yields
$$
  b(1-|B_0|^2)\ge
     3d_* |B_0|^2+(1-2d_*)|z_0|^2
       -C E|B_0|^2-C J_0 |B_0||z_0| .
$$
Since $1-2d_*>0$, completing the square absorbs the last mixed term at cost $C J_0^2 |B_0|^2$. This is why the second test is included. A first-order bound on the entire score covariance would lose a square root. Using also $\|\mathcal M\|\le1$ we obtain
$$
          \|\mathcal M\|\le (1+3d_*/b)^{-1/2}
                                      +C(E+J_0^2)/b .              \tag{12}
$$
For example replace $3d_*$ in the reciprocal square root by $(3d_*-C(E+J_0^2))_+$ and use the derivative bound. All estimates hold for every unit $A_0$ under the same conditioning.

### Summation

The conditional product over $k$ long ticks acts on the two quaternion factors independently. Both endpoint tensors have norm one. Using (12), telescoping scalar products of norms bounded by one, and then averaging, gives
$$
  \mathbb E_{j,u} W_k^- W_k^+
      \le (1+3d_*/b)^{-k}
       +\frac{Ck}{b}\left(\frac{\log(2M)}b+M^{-3}+\eta\right)
       +C\eta .
$$
Each $k$ may use its own omitted-ring comparison. Summing with $\rho^k$ costs $O(b)$ for the constant and for $k/b$, since $1-\rho\asymp1/b$. The geometric main term is bounded by
$$
 \frac{1}{1-\rho/(1+3d_*/b)}
         =\frac1{1-\rho+3\rho d_*/b}+O(1).
$$
This proves the upper half of (3), completing the estimate.

## 6. An optional logarithmic improvement

The same argument gives (1) with $\log^{3/2}(2b)$ in place of $\log^3(2b)$ and therefore (2) with $\log^{-3/4}(2b)$ in place of $\log^{-3/2}(2b)$. Here is the extra estimate. In §3 let $R_{\rm path}$ be one plus the largest sup distance of a path vertex to the pair. The monotonicity in the second coordinate and depth and the first-coordinate layer crossing bound give $l\le C R_{\rm path}$. For $2\le t\le C M$, a path reaching distance $t$ must use at least $ct$ edges in the shell from $t/2$ to $t$ up to a fixed rounding margin. The expected number of such uses is bounded by
$
      \sum_{\rm shell}|i_e|
           \le C+C t^{3/2}\|i-\nabla f\|_2\le C
$
by (5) and its proof. Hence $\Pr(R_{\rm path}>t)\le C/t$ and $\mathbb E_{\rm path} l^2\le CM$. This improves the loss in (8) to $C M\log^2(2M)/b$. Now choose $M=\lfloor (b/\log^2(2b))^{1/4}\rfloor$. The additive error in (3) is at most
$
        C\big(M\log^2(2M)+bM^{-3}+\log(2M)+1\big)
          \le C b^{1/4}\log^{3/2}(2b).
$
The omitted-ring cost and $b^2/L$ remain negligible. The same integration proves the strengthened assertions.

## 7. Scope

The gain comes from a common spatial dipole response over a range of rectangle lengths of order $b$. The single remaining strong temporal orientation is used twice, for the conditional twisted rings and for positivity along the long direction. The method still costs spatial volume in (1). At the improved cutoff, the exact remaining term in [the signed comparison (6)](WILSON_CYLINDER_ROW.md#4-a-single-common-mean-at-each-repeat-count) is the integral from $-\log w(v)$ to $-\log w(b)$. Controlling that term on the physical scale remains necessary for this approach.
