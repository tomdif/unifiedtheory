# Counting gauge representatives at the accuracy of the first pressure correction

Research argument for review, 24 December 2026 · [Cubic integral](WILSON_THERMAL_CUBIC.md) · [Thermal result](WILSON_THERMAL_HALF.md)

Use the grid, $\mathcal H$, $A$, $S_j$, $\epsilon=b^{-1/2}$, $\ell$, $r$, $K$ of [the integral estimate](WILSON_THERMAL_CUBIC.md#1-conventions-and-statement). Put $k=W-|\mathcal H|$ for the number of excluded **scalar** frequencies. The lower bound applies when at least three periods are $\ge r$. The upper bound uses $\max n_i\le r$, so $k=1$. Both use $\min n_i\ge r/\ell^4$ and $W\le b^{20}$. All claims below are for sufficiently large $b$. Write
$$
 H=2\pi^2 b^{3/2},\quad z_b=\int_{\mathrm{SU}(2)}
         e^{-b(1-\operatorname{Re}U)}\,dU,\quad
 Z=z_b^{-3W}\int e^{-b\sum_p(1-\operatorname{Re}U_p)}\prod_e dU_e ,
$$
where the real part is half the defining trace and Haar has mass one. We derive bounds reducing $\log Z$ to the Gaussian integral with no unspecified per-site error at order $1/b$. In particular the log cost in the lower bound for gauge multiplicities will be $O(k\ell)$.

## 1. Gauge columns and the volume expansion

Let $\mathcal L=\ker d_{\mathcal H}^*$ in all links, with $d_{\mathcal H}$ the ordinary gradient on the high site frequencies. This comprises the transverse high space and all $12k$ low link coordinates. Consider the map from a site gauge $g$ and $z\in\mathcal L$ to
$$
             U_e=g_x^{-1}\exp(\epsilon z_e)g_y,\qquad e=(x,y).
$$
Use the round group metric scaled in lengths by $\epsilon^{-1}$ on each group, so its volume is $H$ times probability Haar. Use Euclidean volume on the slice. At any $g$ it suffices by invariance to compute at identity with tangent generators $\epsilon h$. In scaled log coordinates the slice columns are inclusion and the gauge columns are
$$
 d+\epsilon K_z+\epsilon^2 L_z+O(\epsilon^4),\quad
 (K_z h)_e=[z_e,h_x+h_y]/2,\quad
 (L_z h)_e=[z_e,[z_e,h_y-h_x]]/12 .                               \tag{1}
$$
Here $[a,c]=2a\times c$. To see the absence of a cubic term differentiate $\log(e^{-t\epsilon h_x} e^{\epsilon z_e} e^{t\epsilon h_y})/\epsilon$ at zero. The two endpoint multipliers, with their respective signs, have generating functions $s/(e^s-1)$ and $s/(1-e^{-s})$ at $s=\epsilon\operatorname{ad}_{z_e}$. The remainder is local and bounded by $C\epsilon^4\|z\|_\infty^4$ per block.

Keep all slice columns and just the high gauge columns. Put
$$
 U_0=d_{\mathcal H}\Delta_{\mathcal H}^{-1/2},\qquad
 M_z=U_0^* K_z\Delta_{\mathcal H}^{-1/2},\qquad
 N_z=U_0^* L_z\Delta_{\mathcal H}^{-1/2}
$$
using inclusions into site space where needed, with $\Delta_{\mathcal H}=d_{\mathcal H}^* d_{\mathcal H}$. Projecting the gauge columns onto $\operatorname{ran} U_0$ supplies the scalar determinant $(\det_{\mathcal H}\Delta)^{3/2}$ and a relative determinant. The remaining link metric volume density in log coordinates is $\prod_e\operatorname{sinc}^2(\epsilon|z_e|)$. On a polylogarithmic sup tube the resulting minor has absolute value
$$
 (\det_{\mathcal H}\Delta)^{3/2}
 \exp\{\epsilon^2 J_2(z)+\epsilon^3 J_3(z)+\widetilde O(\epsilon^4 W)\},
                                                                    \tag{2}
$$
where traces include colors and
$$
 \begin{split}
 J_2&=\operatorname{tr}N_z-\tfrac12\operatorname{tr} M_z^2
                                    -\tfrac13\sum_e |z_e|^2,\\
 J_3&=-\operatorname{tr}(M_z N_z)+\tfrac13\operatorname{tr}M_z^3 .
 \end{split}                                                       \tag{3}
$$
The linear trace is zero by color skew. The normalized perturbation has operator norm $\widetilde O(\epsilon r)=o(1)$ and fourth Schatten power $\widetilde O(\epsilon^4 W)$ by the frequency sums in the [integral estimate, §2](WILSON_THERMAL_CUBIC.md#2-the-change-of-variables). These bounds justify the log series through degree three also for nonsymmetric matrices. The local fourth-order remainder after normalization has trace norm $\widetilde O(\epsilon^4 W)$ by the first inverse power sum. Products of total degree at least four in the first three powers of the perturbation satisfy the same bound by Schatten Hölder.

For clarity, $\|M_v\|_{S_2}\lesssim_{\sim}\|v\|$ by the inverse diagonal bound. The same estimate holds for $N_z'[v]$ on the tube, by the sup bound on $z$. The trace of $N_z$ is a sum of local quadratics with bounded coefficients, since $U_0$ is isometric and the row norms of $\Delta_{\mathcal H}^{-1/2}$ are polylogarithmic. This proves the quadratic form bound on $J_2$. Differentiating (3) and using the $S_2,S_2$ and $S_2,S_4,S_4$ trace inequalities gives $|\partial_v J_3|\lesssim_{\sim}\sqrt W\|v\|$. Homogeneity bounds $J_3$ itself. Translation and reflection invariance follow from equivariance of the exact map, metric and high projection. In particular reflecting an axis reverses and shifts its oriented links.

## 2. A lower bound by the coarea formula

Use **all** site gauges, the high transverse field $Ax$ in a fixed large polylogarithmic tube, and each of the $12k$ low link coordinates in an orthonormal real basis in $[-b^{-60},b^{-60}]$. The low field has norm $O(b^{-50})$. In all Taylor expressions it can be replaced by zero with total error $o(b^{-3})$ by $W\le b^{20}$, the sup bound and (3). The coarea Jacobian to link space is at least the minor (2) by the sum of squares formula. In particular the map on the ambient open tube is a submersion. We bound the volume of the part of each fiber in the specified domain, in dimension $3k$.

Choose a grid of vertices at distance at most $Cr$ from every site with cardinality at most $C\prod_i(1+n_i/r)\le C' k$. The last estimate counts the frequencies with $|p|_\infty<1/r$, allowing an absolute factor per direction. Partition the gauges at the grid vertices into bins from a fixed finite cover of the group with diameter sufficiently small. There are at most $\exp(C k)$ assignments. In a given fiber and bin fix one representative $(g_0,z_0)$. Each other representative has
$$
 e^{\epsilon z_e}=q_x^{-1} e^{\epsilon z_{0,e}} q_y,\qquad
                         q_x=g_{0,x}g_x^{-1}.
$$
Hence adjacent $q$'s are within $\widetilde O(\epsilon)$, and at the grid vertices they are as close to identity as specified by the bins. Since $\epsilon r$ times the tube power tends to zero, we can write $q=e^h$ with $\|h\|_\infty\le\rho$ for a sufficiently small fixed $\rho$, and $\|dh\|_\infty\lesssim_{\sim}\epsilon$.

For two such points let $\xi=h-h'$. From the local formula
$$
 \epsilon z=\epsilon z_0+dh+E(h),\qquad
 \|E(h)-E(h')\|\le C\rho\|d\xi\|+\widetilde O(\epsilon)\|\xi\|      \tag{4}
$$
one has control by just the low projection of $\xi$. Indeed the error is analytic in $(h_x,h_y-h_x,\epsilon z_{0,e})$. Its common-site derivative vanishes when the last two arguments vanish, and its difference derivative vanishes at the origin. The line between the two inputs has the same small bounds. Project the difference of (4) to the high gradients. The left side vanishes. As $\|\xi_{\rm hi}\|\le Cr\|d\xi_{\rm hi}\|$ and $\|d\xi_{\rm lo}\|\le C\|\xi_{\rm lo}\|/r$, absorb the high term for small $\rho$ then large $b$. This gives
$$
 \|d\xi_{\rm hi}\|\le C\|\xi_{\rm lo}\|/r,\qquad
 \|\xi\|\le C\|\xi_{\rm lo}\|.
$$
It follows from (4) and the scaled group metric that the inverse of the low log projection within this part of the fiber is single-valued and $C/\epsilon$-Lipschitz in the ambient product distance, including the field coordinates. Its domain is contained in a Euclidean ball of radius $C\sqrt W$ in $3k$ dimensions. The Hausdorff volume bound for Lipschitz maps gives at most $(C\sqrt W/\epsilon)^{3k}$ in this bin. Hausdorff measure for the ambient Riemannian metric induces the usual submanifold volume. Summing bins proves the uniform fiber bound $\exp(O(k\ell))$.

Integrate the Boltzmann weight against the minor on the domain, divide by this bound and apply coarea. Passing to probability Haar on the target costs $H^{-4W}$, while site volumes contribute $H^W$. The low cubes cost $O(k\ell)$ in log. The transverse Gaussian contributes
$(2\pi)^{9(W-k)/2}(\det_{\mathcal H}\Delta)^{-9/2}$.
By the radial integral on the unit three-sphere,
$$
 z_b=H^{-1}(2\pi)^{3/2}
             \big(1-3/(8b)+O(b^{-2})\big).
$$
For example use squared sinc and the quartic term of $1-\cos$ with a standard three-dimensional Gaussian. The two corrections are $-3/3$ and $15/24$. Outside radius $\ell$ in scaled coordinates the error is superpolynomial by the quadratic lower bound on $1-\cos$ on $[0,\pi]$. Write
$$
 C_{\mathcal H}(a)= W^{-1}{\bf E}
       \{J_2(a+Y)-S_4(a+Y)+S_3(a+Y)^2/2\}.
$$
Taylor expansion of the action has local remainder $\widetilde O(\epsilon^4)$ after the quintic term and the factor $b$. The [cubic integral (1)](WILSON_THERMAL_CUBIC.md) at $a=0$ therefore gives
$$
 \log Z\ \ge\ -3\log\det_{\mathcal H}\Delta
       +\frac{W}{b}\left(\frac98+C_{\mathcal H}(0)\right)
       -\widetilde O(W/b^2)-O(k\ell).                              \tag{5}
$$
All nonzero scalar eigenvalues omitted from the determinant have log bounded in absolute value by $C\ell$, so it can equally be replaced by the full primed determinant.

## 3. One rectangle at a time on the smaller upper torus

Now assume $\max n_i\le r$. This section supplies the localization estimate directly, using the [companion rectangle argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md#1-the-simultaneous-estimate) in a case where all exceptional ticks can simply be discarded. We need a simultaneous high probability event for polynomially many rectangles, with **one rectangle in each moment bound**. The result is
$$
 |1-U_{\rm rect}|\le C\ell\sqrt{wd/b}\quad
 \text{on all coordinate rectangles of sides } w,d
 \text{ up to their periods},                                      \tag{6}
$$
with probability at least $1-b^{-10}$. The norm is Euclidean chord. Split any full-period side into two shorter sides, using bi-invariance and the triangle inequality. It remains to treat $1\le w\le d$ both strictly shorter than their periods.

Use the long axis as time of period $L$. Gauge-fix the two long sides to identity, a forest, by successive changes of vertex gauges and Haar invariance. On each active tick the integration of the remaining temporal bonds projects at all spatial vertices except the two endpoints of the short path. Call the omitted set $J$ and the projection $\Pi_J$. On inactive ticks $J$ is empty. The chord is the norm of the difference of the two short products. Each signed coordinate of this difference telescopes over $d$ ticks.

Here are the transfer estimates in the conventions of this proof. Write $K_0$ for the unprojected symmetric transfer, with magnetic half weights. It has electric kernel proportional to $\exp(-b\sum_e |x_e-y_e|^2/2)$ and factors as $B_0^*B_0$ via ambient Lebesgue Gaussians proportional to $\exp(-b\sum_e|z_e-x_e|^2)$ with the half weights. A comparator $B_0^* U B_0$ with unitary $U$ commuting with the induced rotations away from $J$ commutes with $\Pi_J$. Its product with that projection has Schatten $L$-norm at most $(\operatorname{Tr} K_0^L\Pi_J)^{1/L}$ by the $2L,2L$ product inequality applied to $B_0\Pi_J$. Moreover
$$
 \operatorname{Tr} K_0^L\Pi_J
       \le (C b^{3/2})^{|J|}\operatorname{Tr} K_0^L\Pi_\varnothing .
$$
The ratio is the density of the closing time holonomies at identity after gauge fixing all but the closing bonds. Given every other link, the conditional law of a single bond is a translated spherical exponential of concentration at most $6b$. Its density maximum is $\le C b^{3/2}$ by integrating on a cap of radius $1/\sqrt b$. Apply this successively to product neighborhoods of holonomies before gauge fixing, conditioning on the other bonds. Continuity gives the density bound. Schatten Hölder for the trace over all ticks thus costs $\exp(O(\ell))$ relative to the original partition, even though the projections vary.

For $w=1$ multiply each active kernel by $\exp(g\cdot(y-x))$, $|g|=\sqrt{b/d}$, on that link. Completing the square yields the ambient translation comparator times $\exp(|g|^2/(2b))$. Signed coordinates and the preceding trace bound give the claim for every width-one strip, to any fixed inverse power probability by increasing $C$. Interchange axes as needed. A union bound gives an event $\mathcal E$ of probability at least $1-b^{-12}$ controlling all such strips at once. The number of strips is polynomial in $b$.

For larger $w$ bound the tilted moment **with the indicator of $\mathcal E$**. Write $v=\sqrt{b/(wd)}$, take a signed coordinate vector $g$ of length $v$ and use on the short path
$$
 F(x)=g\cdot\prod_{i=1}^w \frac{2x_i}{1+|x_i|^2}
$$
in ambient quaternion space. On unit inputs this is the desired coordinate. Every factor has norm at most one with bounded derivatives through order three, so $\|\nabla F\|\le C\sqrt w\,v$ and $\|F''\|_{S_2}\le Cwv$ by counting bounded blocks. Use as two ambient unitaries the pullbacks by $\phi_\pm(z)=z\pm\nabla F(z)/(2b)$ with square root Jacobian factors. They are diffeomorphisms by contraction of each inverse and commute with the induced rotations fixing the path endpoints. Apply the plus sign to the factor at $y$ and the minus sign at $x$. This is a positive kernel comparator of the above form. Its log ratio to the ordinary kernel is at least
$$
 \delta\cdot{\bf E}\nabla F(Z')-Cwv^2/b-Cw^2 v^2/b^2,\qquad
 \delta=y-x,\quad Z'\sim N((x+y)/2,I/(4b)).
$$
Indeed expansion of the squares gives the linear term and $-|\nabla F|^2/(2b)$. The product volume factor is $\det(I-(F''/(2b))^2)^{1/2}$. Use Jensen and the Hessian bounds. The two scalar errors sum to $O(1)$ over the active ticks.

On $\mathcal E$, in the frames of the actual temporal bonds, $|\delta_i|\le B_0'/\sqrt b$ and $|Y_j X_j^{-1}-1|\le u_0=B_0'\sqrt{w/b}$ for every prefix of the two products $X_j,Y_j$, with $B_0'=C\ell$. The latter chords are precisely width-one strips. We verify the one-tick midpoint estimate
$$
 |F(y)-F(x)-\delta\cdot{\bf E}\nabla F(Z')|
             \le C v w^2(B_0')^3/b^{3/2}.                         \tag{7}
$$
Averaging changes each block of the midpoint gradient by $\le Cwv/b$ by independence, Taylor to second order on each bounded factor or derivative, and telescoping. Put
$a_i=X_{i-1}\delta_i x_i^{-1}X_{i-1}^{-1}$.
Then $\prod_{i\le j}(1+a_i)=Y_j X_j^{-1}$ and $\sum|a_i|\le\zeta=wB_0'/\sqrt b=o(1)$. The sum of the $a_i$ on a prefix differs from the product minus one by at most $u_0\zeta$, by telescoping. Suffix sums are differences of two such sums. In the ordered product $\prod(1+t a_i)$ each coefficient of degree $j\ge3$ is bounded by $C u_0^2\zeta^{j-2}/(j-2)!$ by fixing the middle indices and summing the first and last ones independently. The endpoint difference minus the derivative at $1/2$ kills degrees zero through two. This proves the required estimate for the unextended product, after multiplying on the right by $X_w$. At the midpoint $(x_i+y_i)\cdot\delta_i=0$, so the radial extension multiplies the directional derivative by $1+O(w(B_0')^2/b)$. The unextended derivative has norm at most $v\zeta$. This proves (7).

The sum of (7) over $d$ ticks is at most $C w^{3/2}d^{1/2}(B_0')^3/b=O(1)$ by choice of $K$. The tilt telescopes since the endpoint rotations are fixed. Drop the event in the positive comparator integral and apply the trace bound. Thus the restricted moment is at most $\exp(C\ell)$. One of eight signed coordinates reads at least half the chord. Exponential Markov and a union bound prove (6).

## 4. Covering the upper integral

In addition to (6) impose the four straight loop pins of [the simultaneous winding estimate, §2](WILSON_LARGE_VOLUME_THERMAL.md#2-four-root-loops) at one common root, requiring distance $\le\epsilon$ from identity. We recall the argument. Regard one pinned direction as time. The product of the other imposed indicators is a nonnegative gauge-invariant multiplication $M$ on its reference cut. The density of the root closing rotation with this insertion is proportional to the trace of that rotation against the positive trace-class operator
$$
        \Pi_{\{o\}} K_0^{L/2} M K_0^{L/2}\Pi_{\{o\}} .
$$
It commutes with the root rotation action. Therefore the character coefficients of the density are nonnegative. Integrate against the convolution of a radius-$\epsilon/2$ ball indicator with its reflection divided by its mass. This function is bounded above by the target indicator, has nonnegative character coefficients and constant coefficient $\ge c b^{-3/2}$. Keeping just this coefficient and iterating proves probability $\ge c^4 b^{-6}$ for the four pins. The trace argument works for odd periods by positivity and functional calculus for the half powers. Intersecting with (6) still costs only $O(\ell)$ in log.

Here are details of the small-field cover, using [periodic interpolation](WILSON_PERIODIC_PRESSURE.md#2-a-gauge-near-a-constant-background). Put the same unit quaternion at every corner of the fundamental box based at the root. The maximum transported difference divided by edge length is at most $\epsilon/\min n_i$ on the initial grid. Bisect each interval down to unit mesh at integer midpoints. At a new vertex use the multilinear weights of the parent corners, transporting each corner value to the vertex along coordinate-order paths using the links, with inverse links for reversed steps as appropriate. Keep the averages unnormalized. They have norm at most one and agree on shared and periodic faces. On a child edge of length $a'$ along direction $i$, compare the two averages after transport along the edge. Move this edge past transverse segments at unchanged weights. The remaining weight differences pair opposite parent corners in direction $i$, with total positive weight $a'/h_i$ where $h_i$ is the parent length. Move the parent edge to compare those corner values. All commutations cost the corresponding rectangle chords. Thus the slope increases by at most
$$
 C\ell\epsilon\sum_{j\ne i}
     \big(\sqrt{h_j/a'}+\sqrt{h_j/h_i}\big)
$$
by (6). Here $h_i/a'\le3$, and the aspect ratio is at most $C\ell^4$ even once individual intervals stop splitting. To check normalization, expand a final average in paths from the root, prepending up to four full root edges. These cost $O(\epsilon)$ by the pins. Sort each path into coordinate order, cancelling backtracking. At each depth $j$ there are boundedly many segments of length at most $Cr2^{-j}$ apart from stationary directions with no motion. Commuting pairs costs in total at most $C\ell\epsilon r\sum_{i,j\ge0}2^{-(i+j)/2}=o(1)$. All resulting paths agree. Hence the final averages have norm at least $1/2$ and normalization costs a bounded factor on slopes. The vertex section gives a gauge with unscaled link logs $\widetilde O(\epsilon)$.

For the ordinary co-closed gauge put $R_0=\Delta^+d^*$ with the mean-zero inverse. Its row sum norm is $\widetilde O(r)$ and that of $dR_0$ is $\widetilde O(1)$. For a proof, integrate the periodic heat semigroup with one or two differences up to $Cr^2\ell$. The infinite one-dimensional heat kernel has first difference of $\ell^1$ norm $O((1+t)^{-1/2})$. For $t\ge1$ use Cauchy–Schwarz with weights $1+j^2/t$ and Parseval on $(e^{ip}-1)e^{-4t\sin^2(p/2)}$ and its derivative, whose squared integrals are $O(t^{-3/2})$ and $O(t^{-1/2})$. The small-time bound follows from total mass. Use products, periodization and splitting time in half for two differences. The remaining tail is negligible by the nonzero spectral minimum $\ge c/r^2$ and the polynomial size. For an unscaled input $v$ solve
$$
 h=-R_0(v+E(h))
$$
with the local error in (4), now using $v$ instead of $\epsilon z_0$. On mean-zero fields with $\|h\|_\infty/r+\|dh\|_\infty\le\epsilon\ell^{C'}$, for sufficiently large fixed $C'$, the map sends this ball into itself and is a contraction. Indeed the error has Lipschitz constant $\widetilde O(\epsilon r)$ in this norm by the derivative argument in (4), and the output norm of $R_0$ costs only log powers. Thus the slice can be taken with $d^*z=0$ and $\|z\|_\infty\le\ell^{C''}$. The constants are independent of $K$ chosen sufficiently large.

Fix one site gauge at identity by conjugating the slice. The area formula for this covering chart gives an upper bound, allowing overlaps. The projection of the gauge columns kills constants exactly, since constant rotations preserve the slice. Thus the relative determinant (2) is unchanged on passing from mean-zero to rooted site variables. At zero the scalar determinant is the rooted cofactor $\det'\Delta/W$, and the gauge volume has one less factor $H$. Each change costs $O(\ell)$ in log. In the slice write $z=a+Ax$ with $a$ the spacetime average. Its 12 coordinates have orthonormal volume factor $W^6$ and a polylogarithmic integration range. Enlarge the tube for $Ax$ to a sufficiently large log power and use (1) of the [integral estimate](WILSON_THERMAL_CUBIC.md) at each fixed $a$. The same normalization as in (5) proves
$$
 \log Z\ \le\ -3\log\det'\Delta+
    \frac Wb\left(\frac98+\sup_{|a|\le\ell^{C'''}}
                                     C_{\mathcal H}(a)\right)
                   +\widetilde O(W/b^2)+O(\ell).                 \tag{8}
$$
In particular the cost outside the terms proportional to $W$ is only $O(\ell)$, even for the growing aspect ratios used here. The [flat-background calculation](WILSON_THERMAL_HALF.md) bounds the supremum in (8).

