# Unit quaternion blocking on the Wilson bridge

[Nine-path attenuation](WILSON_SYM9_ATTENUATION.md) · [Gemini's linear map](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE7_ONESHOT_LUV.md) · [Bridge variables](WILSON_BRIDGE_PATHS.md) · [Finite checks](scripts/wilson_polar_block.py) · [Record](data/wilson_polar_block.json)

Restoring unit length changes the behavior of the nine-path construction. The [uniform attenuation after conditioning](WILSON_SYM9_ATTENUATION.md#8-uniform-control-after-conditioning-on-every-compact-observation) applies before this normalization. On the first doubling a neutral coarse plaquette has variance comparable to $b^{-2}$ and a compact pin of strength $\kappa\gtrsim b$ retains a positive fraction of that variance. A smooth version agrees with polar normalization except on an event of probability $O(e^{-cb})$ per block. It has the same derivative at the identity as the proposed linear map.

There are two limitations. The first derivative of literal polar normalization has infinite fourth moment. Every smooth, globally defined, gauge-covariant unit block on angular inputs has worst-case derivative norm at least $\sqrt L$ at spacing $L$. For local translation-covariant blocks the obstruction also appears in a **neutral plaquette trace**. The latter statement concerns a worst-case estimate. It gives no lower bound of order $\sqrt L$ at a typical Wilson configuration.

## 1. Two maps

Use the stationary unprojected temporal-gauge bridge at time $0\le s\le1$ from [the path comparison](WILSON_BRIDGE_PATHS.md#1-which-observations-qualify),
$$
 X=(1-s)U_0+sU_1+\sqrt{s(1-s)/b}\,G,\qquad Y_e=X_e/|X_e|.
$$
Here $G$ has independent standard Gaussian coordinates. Zero inputs have probability zero. Use a spatial torus of even side $n\ge6$ and $b\ge1$. All constants for a first doubling are uniform in $n,s$.

For a coarse link take the [nine transverse offsets](WILSON_SYM9_ATTENUATION.md#1-the-precise-nonlinear-map) with weights $(1/4,1/2,1/4)$ in each transverse axis. Move to the offset, traverse two longitudinal edges, and return. For diagonal offsets allow the usual symmetrization over shortest connector orders. Write $B$ for the convex average of the unit path products and $P$ for the central straight product. The polar output is $F=B/|B|$ whenever defined.

For the smooth alternative set $Q=P^{-1}B$. Fix a smooth cutoff $\chi$ in $[0,1]$ equal to zero on $(-\infty,1/2]$ and one on $[3/4,\infty)$. Define
$$
 F_{\rm sm}=P\exp\left[\chi(\operatorname{Re}Q)\log(Q/|Q|)\right] .       \tag{1}
$$
The bracket is set to zero when $\operatorname{Re}Q\le1/2$. Else use the principal logarithm on the positive hemisphere. The link has unit norm and is smooth on every angular configuration. Its derivatives of each fixed order are bounded by constants on this fixed stencil. Endpoint gauge transformations act by left and right multiplication since $Q$ transforms by conjugation at the terminal vertex. The formula respects reversal with conjugate path families, and multiplication of all paths by a common center sign multiplies the result by the same sign.

At the identity the path derivatives are imaginary quaternions, so normalization does not change their weighted sum. The derivative of (1) under $k$ doublings is exactly the composed linear path-sum map at $L=2^k$. The construction is local. All fine vertices used by one output lie within sup distance $<2L$ of its start, by the geometric sum of the step radii.

For a globally smooth **ambient pin** at the first doubling one can take
$$
 h(X)=\kappa F_{\rm sm}(Y)\prod_{e\ {\rm in\ stencil}}\sigma(|X_e|),
$$
where $\sigma$ is a smooth cutoff in $[0,1]$, zero below $1/4$ and one above $1/2$. Extend by zero at missing directions. Every fixed derivative is bounded by $C_k\kappa$ on the whole stencil. The cutoff is needed for a smooth extension to zero inputs. At the all-zero input, independent endpoint gauges would preclude an equivariant unit output.

## 2. Stationary concentration and the exact singularity

For a first doubling, with absolute positive constants,
$$
\begin{aligned}
 \Pr\{\operatorname{Re}(P^{-1}B)<3/4\}
       +\Pr\{\min_{e\ {\rm in\ stencil}} |X_e|<1/2\}&\le C e^{-cb},\\
 c b^{-1}\le\mathbb E(1-|B|^2)&\le C b^{-1}.
\end{aligned}                                                       \tag{2}
$$

$$
 c e^{-Cb} r^4\le\Pr\{|B|<r\}\le C e^{-cb} r^4
                      \qquad(0<r\le1/4).                          \tag{3}
$$
The upper bounds on rare events in these formulas use stationarity. They are not asserted uniformly at arbitrary prescribed exterior cuts.

**Local control.** Every spatial face price $1-\operatorname{Re}U_p$ in $U_0$, and every temporal price $1-(U_0)_e\cdot(U_1)_e$ in the common frame, has a uniformly bounded exponential moment at parameter $b/8$. To see this, first take a periodic time length $T$ on the spatial torus. The [marked-cell bound](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus) applies to this rectangular geometry by the same stripwise Schatten Hölder argument. A positive mark in one unit four-cell repeated over every strip in each direction gives
$$
 \log\mathbb E e^{b(1-\operatorname{Re}U_p)/8}
 \le V^{-1}\log[Z(b/2)/Z(b)],\qquad V=Tn^3 .
$$
Use the price convention for $Z$. The tree lower bound leaves $3V+1$ links in radius-$b^{-1/2}$ caps. For the upper bound keep only temporal faces through the first $T-1$ steps, producing $3V(1-1/T)$ integrals each at most $C b^{-3/2}$. The resulting bound is $C(1+(\log b)/T)$. Take $T\to\infty$ at fixed $b,n$. Positivity of the continuous transfer kernel gives the Perron pair in this limit. At a marked temporal step integrate the connector by changing the upper frame. The gauge-invariant Perron factors are unchanged and the unprojected stationary pair remains, with precisely the indicated dot product. This proves the moment bound for both types of face.

Consequently each of $|X_e-(U_0)_e|$ and $|Y_e-(U_0)_e|$ has tail at most $C e^{-cb u^2}$ at threshold $u>0$, using the Gaussian noise and $|Y_e-(U_0)_e|\le2|X_e-(U_0)_e|$. A path product differs from the central one by at most a fixed sum of these errors and spatial plaquette chords. Indeed one can commute the transverse steps past the longitudinal steps one square at a time and cancel opposite steps. Different connector orders require at most one additional square per end. For a coarse square the four central runs bound a two-by-two square, also with a fixed filling. Thus every path difference and every resulting coarse plaquette chord for $F$ or $F_{\rm sm}$ has this same tail with adjusted constants. For the polar map use $|F-P|\le2|B-P|$. For (1) use agreement near $P$ and boundedness elsewhere.

The first line of (2) follows. Also $1-|B|^2\le2(1-P\cdot B)$ is at most the weighted sum of squared path differences from $P$. The lower bound follows from [the two central tilts](WILSON_SYM9_ATTENUATION.md#2-uniform-loss-of-a-single-coarse-link),
$$
 1-\mathbb E |B|^2\ \ge\ \tfrac38[1-(20b/(20b+3))^2] .
$$

**Small balls.** Use [the simultaneous variables](WILSON_BRIDGE_PATHS.md#2-a-conditional-density-estimate-on-the-bridge) $A=U_0$, $D=U_0^{-1}U_1$, $R=U_0^{-1}X$ componentwise. Given $D,R$, the exterior cuts and all other $A$ links, one $A_e$ has a linear Haar tilt of length at most $10b$. Its direction in $Y$ is obtained by a fixed right multiplication. This holds also at the endpoint times.

Free one longitudinal link in the center and one in a cardinal offset run. These links occur in no other path in the family. With the other variables fixed,
$$
                         B=D'+V/4+W/8 ,
$$
where $V,W$ are the two path products. Under product Haar on the free variables they are independent Haar. The sum has bounded Lebesgue density in $\mathbb R^4$, uniformly under translation by $D'$. In fact its squared radius before translation is $1/16+1/64+(V\cdot W)/16$, with $V\cdot W$ having bounded density proportional to $\sqrt{1-u^2}$. The angular distribution is uniform and the radius is bounded below by $1/8$.

The actual conditional density $p$ of $V,W$ relative to this product Haar has log variation at most $10b$ times the sum of the two chord displacements, by the two single-link conditionals. At any point with $|B|\le1/4$, perturbing both coordinates in caps of radius $1/(10b)$ keeps $|B|<1/2$ and changes $p$ by at most a fixed factor. Hence
$$
 \sup_{\{|B|\le1/4\}} p\le C b^6\Pr(|B|<1/2\mid\text{fixed data}).
$$
Multiply by the Haar small-ball bound $Cr^4$, average, and use the first line of (2), absorbing the polynomial into the exponential.

For the lower bound free the whole fixed stencil instead. Its conditional density in the angular variables is bounded below by $e^{-Cb}$ by successive single-link variation. Under product Haar, the map to $B$ has a regular zero. Take all connectors equal to identity. Partition the longitudinal runs according to which of their transverse offsets are nonzero. The four classes have equal mass $1/4$. Assign the four corresponding products $1,-1,i,-i$ by their first longitudinal links, taking the center to $1$ and one cardinal direction to $i$. The derivative in the center supplies all three imaginary coordinates with factor $1/4$. That cardinal link supplies a real coordinate with factor $1/8$. A regular coordinate chart therefore gives Haar mass at least $cr^4$ for sufficiently small $r$, and reducing $c$ covers the stated interval. This proves (3).

**Derivative threshold.** Let $D_Y$ denote differentiation in the product angular metric. Off the zero set,
$$
                 \frac1{4|B|}\le \|D_Y F\|_{\rm op}\le\frac C{|B|}.
$$
For the lower bound use the three-dimensional tangent space from the central run, of which at least two dimensions survive orthogonal projection onto $B^\perp$. The upper bound follows from the finite family. Thus $\mathbb E\|D_Y F\|_{\rm op}^p$ is finite precisely for $0<p<4$. Below four it is uniformly bounded, by (3) and integration of the tail. The singularity is genuine even though it occurs in a region of exponentially small probability. Equation (1) avoids it without changing the first-order symbol.

## 3. A neutral signal with a matching variance bound

Let $Z$ be the real part of the product of four outputs around one elementary coarse plaquette. Use either $F$ or $F_{\rm sm}$. For all sufficiently large $b$,
$$
                 c b^{-2}\le\operatorname{Var}Z\le C b^{-2}.        \tag{4}
$$
This observable is gauge invariant and invariant under spatial center flips. The upper bound follows from the chord tail in §2 and $1-Z$ equal to half the squared chord.

For the lower bound orient the square from zero in axes $i,j$. In the first edge family choose the cardinal run at offset $-\hat j$, freeing its first longitudinal link. It affects just that run, with weight $a=1/8$. No other edge of the coarse square uses this link. The opposite parallel edge has offsets at $j$-coordinates $1,2,3$, and the two perpendicular families have $i$-directed connectors only on the planes of $j$-coordinate $0,2$. The period assumption ensures distinctness. Fix all data except this link as above. Its full run product $V$ is translated tilted Haar of strength at most $10b$, hence has Haar density at most $C b^{3/2}$ by integrating a radius-$b^{-1/2}$ cap at the mode.

Write the first average as $D'+aV$. With $w$ the conjugate of the remaining three oriented coarse outputs, the polar trace is
$$
       Z=w\cdot\Psi(V),\qquad \Psi(V)=\frac{D'+aV}{|D'+aV|}.
$$
Use this expression also for the smooth first output on the event of agreement. Both $D'$ and $w$ are fixed under the conditioning. Except on probability $C e^{-cb}$, the first output agrees with the polar map and $V\cdot\Psi(V)\ge1/2$ by the local path bounds. On that last domain the Jacobian in the round metrics is
$$
       (a/|D'+aV|)^3 |V\cdot\Psi(V)|\ge a^3/2.
$$
Indeed the tangent projection loses the cosine of the angle between the normals. The map is injective on this domain since the ray through $\Psi(V)$ intersects the translated sphere with positive outward dot product only at the farther crossing. Thus the image of the restricted conditional measure has density at most $C b^{3/2}$ relative to Haar, without normalizing the restriction.

Fix $K$ so large that $\Pr(1-Z>K/b)\le1/8$ by the chord tail. The Haar measure of the set with $w\cdot\Psi$ in $[1-K/b,1]$ and in any interval of width $2u/b$ is at most $C\sqrt K\,u b^{-3/2}$ by the same scalar density used in §2. For **any** predictor $J$ measurable in the fixed data we therefore have
$$
              \Pr\{|Z-J|\le u/b\}\le1/8+C e^{-cb}+C\sqrt K\,u .
$$
Choose $u>0$ small and then $b$ large to make this at most $1/2$. This proves even a lower bound $u^2/(2b^2)$ for the mean conditional variance given the fixed data. The use of the good event costs only its unconditional failure probability.

**Compact observation.** Independently pin each coarse link to $W_e$ with normalized density proportional to $\exp(\kappa F_e\cdot W_e)$ against Haar, replacing $F$ by (1) if desired. Let $Z_W$ be the analogous observed plaquette. For each fixed $\alpha>0$, uniformly for $\kappa\ge\alpha b$ and large enough $b$,
$$
       \frac{\operatorname{Var}(\mathbb E[Z\mid W])}
            {\operatorname{Var}Z}\ge c_\alpha>0 .                 \tag{5}
$$
In fact $\mathbb E[Z_W\mid X]=c_1(\kappa)^4 Z$ with $c_1=I_2/I_1$, by independent rotations. The pin's squared chord has $k$-th moment $O_k(\kappa^{-k})$ for $\kappa\ge1$, by integrating the scalar Haar density against the tilt. This also gives $1-c_1(\kappa)=O(1/\kappa)$. The triangle inequality for the products gives $\operatorname{Var} Z_W\le C(b^{-2}+\kappa^{-2})$. Apply Cauchy–Schwarz to the covariance of $Z_W$ and $\mathbb E[Z\mid W]$, using (4). For the smooth ambient pin the conditional identity differs on probability $C e^{-cb}$ by (2). Both the covariance error and the change of the second moment are $O(e^{-cb})$ by boundedness. Thus (5) still holds.

Moreover the ratio in (5) tends to one when $\kappa/b\to\infty$ and $b\to\infty$. Indeed $\mathbb E|Z_W-Z|^2\le C[(b\kappa)^{-1}+\kappa^{-2}+e^{-cb}]$ by subtracting squared chords, using Cauchy–Schwarz and the fourth moment bounds. Conditional expectation minimizes prediction error. This estimate concerns a local signal at spacing two. It does not identify a slow transfer eigenfunction.

## 4. A worst-case obstruction for every smooth unit block

On angular inputs take any $C^1$ map $\mathcal F$ from fine links into coarse unit quaternion links at spacing $L$ dividing $n$, with $n/L\ge 2$. Require ordinary endpoint gauge covariance, with gauges at coarse vertices given by restriction. Use the unscaled product round metrics. For **each** coarse link $e$,
$$
                  \sup_Y\|D_Y\mathcal F_e\|_{\rm op}\ge\sqrt L .      \tag{6}
$$
There is no locality assumption in (6). The straight product attains equality since each partial derivative is an isometry and the $L$ inputs are distinct.

Restrict all fine inputs to the circle of complex unit quaternions. Constant conjugation by that circle fixes the input and hence each output. Its centralizer in $SU(2)$ is exactly the same circle. In angle coordinates $\theta$ on the fine torus write the lift of the output phase as
$$
                   \phi_e(\theta)=d_e\cdot\theta+u_e(\theta),
                    \qquad d_e\in\mathbb Z^{E},                   \tag{7}
$$
with $u_e$ periodic. Indeed the phase lifts on the universal cover and its increments around coordinate circles are continuous integer multiples of $2\pi$, hence constant. Under a one-vertex circle gauge winding, the link winding is $+1$ at the source $x$ of $e$, $-1$ at its target $y$ and zero elsewhere. Thus $d_e$ is an integer flow of divergence $\delta_x-\delta_y$ on the fine lattice. Testing against the graph distance to $y$ gives $\sum_i|d_{e,i}|\ge L$, so $\|d_e\|_2^2\ge L$. The uniform torus average of $\nabla\phi_e$ equals $d_e$. Jensen proves (6). This use of the abelian submanifold requires no probability estimate on the Wilson field.

**Neutral local version.** Suppose in addition that $\mathcal F$ commutes with translations by coarse lattice vectors and each link depends only on fine links with starts within sup distance $2L$ of its start. Assume $m=n/L\ge10$. For any coarse elementary plaquette $p$ write $Z_p$ for its real holonomy after applying $\mathcal F$. Then
$$
       \int_{\text{circle inputs}}|\nabla_\theta Z_p|^2\,d\theta_{\rm prob}
                              \ge \frac{8L}{5\pi^2}.               \tag{8}
$$
In particular this bound applies to every iterate of (1). For that construction $Z_p$ is center neutral as well as gauge invariant. For general $\mathcal F$ the estimate also holds with $Z_p^2$ on the left, an observable invariant under arbitrary sign changes of the **output** links.

To prove (8), orient $p$ in directions $i,j$. Sum the phase degree vectors along a complete straight coarse $i$-cycle, obtaining $d_{\rm loop}$. For a single $i$-edge use the coordinate function with slope $-1$ in the $i$ direction in a lifted neighborhood of its support. The neighborhood extends at most $2L+1$ each way and embeds since $m\ge10$. Pairing this function with the divergence of the edge degree gives
$\sum_{f\parallel i}d_{e,f}=L$ for fine links in positive orientation. Consequently $\|d_{\rm loop}\|_1\ge mL$. The parallel loop translated by $5L$ in the $j$ direction has disjoint degree support. The difference of these flows equals the sum of the oriented plaquette degrees in a strip of $5m$ coarse squares by cancellation of the interior edges. All have the same one-norm by translation covariance. Thus each plaquette degree $d_p$ obeys
$$
                 \|d_p\|_2^2\ge\|d_p\|_1\ge 2L/5 .
$$
On the circle $Z_p=\cos\phi_p$ where $\phi_p$ is the signed sum of the four lifts. The average of $|\sin\phi_p|\nabla\phi_p$ equals $(2/\pi)d_p$, since a primitive of $|\sin u|-2/\pi$ is periodic. Jensen gives (8). For $Z_p^2$ use $|\sin(2u)|$ with the same mean.

For the angular map (1), a flat sign cocycle on fine links induces its coarse straight-run signs. All paths in a given family agree on these signs, since they differ by elementary face boundaries. Repetition preserves this property. Therefore coarse plaquette traces are invariant under the fine center flips. Their differential also annihilates infinitesimal gauge changes. The coarse real plaquette trace has output gradient norm at most two, so (8) implies a lower bound $\sqrt{2L/5}/\pi$ on the supremum of the differential norm even after projecting both sides orthogonally off gauge directions. The projection on inputs does not change the norm of the pullback of a gauge-invariant scalar, and vertical output vectors pair to zero with its gradient.

**Consequence for a global Hessian test.** Assume the unit map is $C^2$. At a unit input where (6) is attained choose a unit angular tangent vector $v$ realizing that lower bound. On a neighborhood of the angular configurations use a pin $h_e=\kappa\mathcal F_e(X/|X|)$ with constant length, as also holds for radial cutoffs equal to one there. Fix the observation at $W_e=-\mathcal F_e$ on **all** coarse links, evaluated at that input. The negative log likelihood has vanishing gradient there and ambient second derivative along $v$ equal to
$$
                  -\kappa\sum_e |D_v\mathcal F_e|^2\le-\kappa L .
$$
This follows from differentiating the unit norm twice. The pin normalizer is constant locally. At interior bridge time $s$, the negative log density of $X$ has ambient Hessian bounded above by $b/[s(1-s)]$ times the identity. Indeed it is a mixture of Gaussians with this common precision, and differentiation subtracts a positive multiple of the posterior covariance of their means. The pinned negative log density therefore has a direction of curvature at most
$$
                           \frac{b}{s(1-s)}-\kappa L .             \tag{9}
$$
For $\kappa\asymp b$ and interior $s$ fixed, it is strictly negative for large $L$. This persists on an open set of input and observation pairs of positive probability. One cannot get global ambient convexity for such a smooth unit scheme. A localized Poincaré estimate could still hold, and (9) says nothing about the probability of this bad set as $b,L$ increase.

## 5. Literal polar normalization is defined almost surely at every finite depth

Use equal symmetrization of the two transverse orders at each end when both offsets are nonzero. For any even fine side at least four, the single doubling by $B/|B|$ sends **every** absolutely continuous angular input law to an absolutely continuous angular output law. This does not require that the density be bounded. In particular literal normalization can be iterated to $L=2^k$ dividing $n$ whenever $n/L\ge2$. The initial directions are absolutely continuous by the bridge conditioning in §2.

The proof uses the full row rank of the derivative at the identity. For a fine Fourier mode $p$, let $z_j=e^{ip_j}$ and $c_j=(2+z_j+z_j^{-1})/4$. The coefficient in row $i$ giving the coarse mode $2p$ is, for distinct $i,j,k$,
$$
 M_{ii}=(1+z_i)c_j c_k,\qquad
 M_{ij}=(1-z_i^2)(1-z_j^{-1})(1+c_k)/8 .
$$
This is the [nine-offset linearization](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE7_ONESHOT_LUV.md), with the same scalar symbol on each of the three colors. The two longitudinal steps contribute $1+z_i$. A transverse step in axis $j$ has signed weight $(1-z_j^{-1})/4$, a factor $(1+c_k)/2$ from the equally likely order of the other axis, and opposite end contribution giving $1-z_i^2$.

At fixed coarse frequency $\theta$ let a row vector annihilate all eight matrices with $z_j^2=e^{i\theta_j}$. In column $j$ its product has form $\alpha(1+z_j)+\beta(1-z_j^{-1})$, where $\alpha$ is its entry $j$ times the two other $c$ factors and both coefficients are independent of the sign choice of $z_j$. The two equations from opposite choices have determinant $2(z_j+z_j^{-1})$. If $\theta_j\ne\pi$ modulo $2\pi$, choose the other signs to make both other $c$ factors positive. Then $\alpha=0$, and this entry vanishes.

Only axes with coarse phase $\pi$ can remain. Choose $z_i=\mathrm i$ on these axes. A single remaining entry vanishes by its diagonal coefficient with appropriate sign choices elsewhere. For two remaining entries, divide their two-by-two submatrix by $1+\mathrm i$. It has diagonal $c_k/2$ and off-diagonal $(1+c_k)/4$. Choose the remaining alias with $c_k<1$, giving eigenvalues $(1+3c_k)/4$ and $(c_k-1)/4$, both nonzero. For three remaining entries the divided matrix has diagonal $1/4$ and off-diagonal $3/8$, with eigenvalues $1,-1/8,-1/8$. Thus the common left kernel is trivial at each coarse frequency. This proves full row rank of the real derivative by complexification.

Finally each output average $B_e$ is polynomial in the quaternion coordinates and is nonzero at identity. Its zero set has Haar measure zero. In a global left frame on the input multiply each block of four ambient output derivative rows by $|B_e|^3$ to obtain the polynomial block $(|B_e|^2 I-B_e B_e^\top)D B_e$. Some minor of order three times the number of coarse links is nonzero at the identity, hence almost everywhere. For these polynomial zero-set claims use stereographic charts omitting one point per sphere and containing the identity. Clearing denominators gives a nonzero ordinary polynomial, whose zero set is null by Fubini and induction on the variables. Outside the exceptional sets the polar map is a submersion. In a countable cover by submersion charts it is coordinate projection, so the preimage of a Haar null set is null. Iterate this argument one scale at a time. It gives no depth-uniform estimate on a small singular value or a density.

**An explicit range of simultaneous regularity.** For either iteration consider the four final edges of one plaquette of side $L$. With probability at least
$$
                    1-C L^3\exp[-c b/L^{2\log_2 14}],            \tag{10}
$$
all polar denominators used to compute it are at least $3/4$, both maps agree throughout this computation, and each final angular output has derivative bounded by $C L^2$ from the maximum single-input tangent norm to its output norm. The conclusion is local to this one computation. For example its failure probability tends to zero at $L\le b^\delta$ for every fixed $\delta<1/(2\log_2 14)$.

Here are details. If the needed fine plaquette chords are at most $d$, a path at transverse offset of Manhattan length $h$ differs from the central product by at most $(2h+\mathbf1_{h=2})d$. Commuting two longitudinal steps through the transverse steps uses $2h$ squares, and a change of transverse order uses at most one more. The masses for $h=0,1,2$ are $1/4,1/2,1/4$. Hence
$$
 |B-P|\le (9/4)d,\qquad 1-\operatorname{Re}(P^{-1}B)\le(33/8)d^2.
$$
For $d\le1/8$ we have $\operatorname{Re}(P^{-1}B)\ge1-33/512$. From $|B-P|^2=(1-|B|)^2+|B||F-P|^2$ one gets $|F-P|\le(5/2)d$. The coarse plaquette chord is at most $4d+4(5/2)d=14d$ by comparing the four central runs. All fine squares used in this comparison lie within sup distance three in fine units from the start of the coarse square.

Require all original $Y$ plaquette chords in the radius-$4L$ neighborhood to be at most $d_0=14^{-k}/8$. The needed squares at successive levels lie there by the geometric sum of the local radii. The chord tail of §2 and a union bound over at most $C L^3$ squares give (10). Induction uses $d_j=14^j d_0$ at level $j$. Each path product has derivative from the maximum input tangent norm at most its length. The average length is four, so differentiation of normalization costs at most $4/(1-(33/8)d_j^2)$ at step $j+1$. The product of the reciprocal factors is bounded by an absolute constant since $\sum_{j<k} d_j^2$ is bounded and the factors are away from zero. Thus the total norm is at most $C4^k$. This elementary estimate has no useful probability bound at $L$ exponential in $b$.

## 6. What survives at arbitrary depth

There is a simple all-depth distinction from [unnormalized attenuation](WILSON_SYM9_ATTENUATION.md#4-what-a-normalized-compact-pin-can-retain). For a gauge-covariant unit map on the stationary bridge, the outputs on **any coarse tree** are independent Haar, even conditional on any gauge-invariant input record. Indeed the bridge law is invariant under simultaneous vertex gauges on its two cuts and the Gaussian field. Averaging independent Haar gauges at the coarse vertices sends any fixed list on a tree to product Haar by successively integrating leaves. For constant-strength pins this gives
$$
 I(X;W)\ge |E_{\rm tree}|\,[\kappa c_1(\kappa)-\log Z_1(\kappa)],
 \qquad Z_1(\kappa)=\int e^{\kappa\operatorname{Re}v}\,dv .
$$
It also gives squared correlation $c_1(\kappa)^2$ between a real coordinate of one output link and the corresponding pin coordinate. This lower bound can consist wholly of gauge information.

A gauge-invariant example at large depth is possible in **nonzero** center flux. Let $A_1,A_2,A_3$ be the three straight winding products of either the iterated smooth block (1) or the literal polar block of §5, rooted at one vertex. Put $G_u=A_1^{u_1}A_2^{u_2}A_3^{u_3}$ for the eight binary triples $u$. Their quaternion Gram matrix has rank at most four and trace eight. Its squared Frobenius norm is at least sixteen. Therefore
$$
               \sum_{u<v}(\operatorname{Re}(G_u^*G_v))^2\ge4 .
$$
Each distinct pair has mean zero under the stationary bridge. A center flip in an axis where $u,v$ differ changes its sign, by the cocycle property above and center invariance of the stationary law. Hence at least one deterministic pair has variance at least $1/7$. For the corresponding reading formed from the pins, the mean squared error is $O(m/\kappa)$ when $\kappa\ge1$. Indeed for one winding product its conditional expected chord squared from the unpinned product is $2(1-c_1(\kappa)^m)\le C m/\kappa$ using independence of its distinct links. Apply the triangle inequality and Cauchy–Schwarz to at most six such factors, allowing repeated use across the words. Consequently when $m=o(\kappa)$ the fraction of variance retained for that pair tends to one.

These all-depth observations prove neither a neutral-sector comparison at exponential blocking length nor coupling to an exterior slow mode. The positive neutral comparison in §3 is for the first doubling. The obstructions in §§2 and 4 explain why extending it using globally bounded polar derivatives or an everywhere convex pin would fail.

Run `python3 -B scripts/wilson_polar_block.py` for the deterministic JSON checks, optionally with `--write`. They check private links, weights, the regular-zero minor, all nine Laurent-polynomial entries of the linear symbol, and the strip winding count for explicit translated paths. They do not estimate Wilson probabilities by simulation.
