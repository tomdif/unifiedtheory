# A low-energy upper bound for arbitrary sparse Wilson readings

Research draft · [Adjoint records](WILSON_ADJOINT_DYNAMICS.md) · [Finite checks](scripts/wilson_spectral_upper.py) · [Data](data/wilson_spectral_upper.json)

**Result for review.** On the ordinary isotropic four-dimensional $SU(2)$ Wilson cylinder, an arbitrary joint reading of at most $b^{1/60-\delta}$ prescribed links has a vanishing low-energy fraction, uniformly in their positions, the nonlinear reading and its amplitude. Here $b$ multiplies $1-\operatorname{Re}U_p$, with the half trace convention. The bound holds relative to the reading's own centered variance. It covers every spatial cut and the short spacetime observations specified below. It also gives decay of the corresponding quadratic forms of the finite observation kernel. The estimate is an upper bound on the actual signal for this class. It assumes no spectral gap.

Under the sharper [large-volume pressure estimate](WILSON_LARGE_VOLUME_THERMAL.md) the power for scattered links increases to $1/15-\delta$. A separate bound for a filled spatial cube gives an even larger class. All these regions still shrink in physical units. There is **no upper bound here for the whole observed matrix on its centered space**. A superposition using more links can have a much larger ratio. These results do not prove the continuum mass gap.

## 1. Statement

Use even spatial side $n\ge b$, $b$ sufficiently large, stationary infinite time and all physical sectors. Let $P$ denote the positive Perron-normalized Markov transfer on $L^2(\pi)$ in the gauge-invariant cut space, $\pi$ the squared Perron vector times Haar. Let $\Pi_\theta$ project onto eigenvalues in $[e^{-\theta},1]$. Energies are in lattice ticks. Tildes on upper bounds allow fixed powers of $\log(2+b)$, independently of volume.

Take integers $m\to\infty$, $H\ge128m$ and
$$
                      H\theta\le m^{-8}.
$$
Use either of the following ranges.

* The direct estimate below takes $m\le b^{1/48}$.
* Assuming the first line of [the large-volume estimate (1)](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review) uniformly at strengths between $b/2$ and $b$, take $m\le b^{1/12}$.

Let $F$ be any centered square-integrable reading of $s\le m^{4/5}$ **arbitrary prescribed links** of the stationary path inside the closed slab $[-H+128m,H-128m]$. On a spatial cut at zero put $JF=F$ for a gauge-invariant cut reading. For a path reading put $JF=\mathbb E[F\mid X_H]$, with $X_t$ the spatial cut at time $t$. This last vector is gauge invariant by the padding. Then
$$
 \boxed{\quad
              \|\Pi_\theta JF\|^2\ \le\
               \widetilde O\!\left(\frac{s^{5/2}}{m^2}\right)
                        \mathbb E|F|^2 .
       \quad}                                                       \tag{1}
$$
For a cut reading, more generally, let $u$ be any unit vector in the band and $F$ any such local function centered in $|u|^2\pi$. Then the same bound holds for $\|\Pi_\theta(Fu)\|^2$ relative to $\|Fu\|^2$. Arbitrary complex amplitudes and mesh-dependent functions are allowed.

For the path reading and a time-reversed second copy separated by $d$ ticks between the padded cuts, or for a cut reading and its translate by $d$, one obtains
$$
  0\le \langle JF,P^d JF\rangle\le
       \left[\widetilde O(s^{5/2}/m^2)+e^{-d\theta}\right]\mathbb E|F|^2.
                                                                    \tag{2}
$$
This follows by splitting the spectrum and using conditional expectation as a contraction. In the [finite observation kernel](WILSON_ADJOINT_DYNAMICS.md#1-a-finite-observation), for any function of the recorded labels built from at most $s$ underlying links, take $H=h+128m$ and translate the two readings apart with this larger padding. Equivalently subtract $256m$ from the original $d$ in (2) when it is larger than $256m$. The numerator is the true two-record covariance. This bound is simultaneous over individual choices of the subset. A sum of such readings obeys the estimate for its **union** of links.

For example on a spatial cut take $m=\lfloor b^{1/48}\rfloor$, $H=128m$, $\theta=m^{-8}/H$. Throughout $s\le b^{1/60-\delta}$, the right side of (1) is at most $\widetilde O(b^{-5\delta/2})$ times the variance. For $d/b^{3/16}\to\infty$ the right side of (2) vanishes in those same units. Under the sharper pressure input take $m=\lfloor b^{1/12}\rfloor$, giving $s\le b^{1/15-\delta}$ and $d/b^{3/4}\to\infty$. For a path reading with larger $H$, the displayed conditions on $H,\theta,d$ apply directly.

**Relation to earlier results.** The [fixed local magnetic algebra](external/yang_mills/LocalMagneticWilsonAlgebraInEverySlowState.txt) and [separated cube products](external/yang_mills/SeparatedWilsonCubeProductsAgainstALowEnergyEigenstate.txt) give qualitative relative suppression for a fixed number of fixed microscopic regions. The companion [boundary variation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/boundary/variation.md) and [local quantum estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/boundary/quantum.md) also allow growth, under different size, separation and operator hypotheses. Here the geometry can be a sparse graph extending across the whole torus without a prescribed minimal separation. We use two weighted endpoints, a same-color cancellation in the force estimate, and dimension-independent Gaussian derivative estimates. These last estimates avoid a loss from summing a second derivative bound separately for every pair of coordinates.

## 2. Pressure differences and a positive weighted path

Write $p_n(c)$ for the infinite-time log partition per four-volume at strength $c$ with normalized Haar and **no** kinetic normalization. We need only
$$
   p_n((1-t)b)-p_n(b)
       =-\tfrac92\log(1-t)+\widetilde O(m^{-8}),\qquad 0\le t\le1/2 .
                                                                    \tag{3}
$$
Under the sharper input, $\log\lambda_n/V=-3I+\widetilde O(1/b)$ with each of the $3V$ kinetic factors per tick divided by $z_b=\int e^{-b(1-\operatorname{Re}U)}dU$. Restoring $3\log z_b$ gives (3), since the elementary three-dimensional Laplace integral is $z_b=C b^{-3/2}(1+O(1/b))$.

Here is a direct proof with error $\widetilde O(b^{-1/6})$. Use even time covers. Erasing $j$ plaquette prices increases a periodic partition function by at most a factor $\exp[Cj\log(2+b)]$, uniformly for $b/2\le c\le b$. This is the [cell reflection estimate](WILSON_NEUTRAL_REDUCTION.md#2-a-spacetime-estimate-for-the-whole-error) without sign twists. Split each price equally among four incident four-cells. Site reflections and Cauchy–Schwarz give the geometric mean of the fully repeated cell integrals, each with exponent the inverse number of cells. At most $4j$ cells are changed, their repeated integrals are at most one, and restricting every link to a $1/\sqrt b$ cap bounds the inverse original partition per cell by $(2+b)^C$. In particular a specified face has probability at most $\exp(-c v+C\log(2+b))$ of price $1-\operatorname{Re}U_p>v$.

Take even $l\asymp b^{1/6}$, fixed across the compared strengths. Tile the cover by disjoint open boxes of $l$ vertices per side, dropping all faces not internal to a box. Take the time length a multiple of $l$ and then to infinity. The fraction of dropped faces is $O(1/l+l/n)$. The Haar integral factors exactly, with the remaining unused links free. The log partition per site of a single open box is between $-C\log(2+b)$ and zero by the cap bound. Thus the difference between $p_n(c)$ and that open-box pressure is $\widetilde O(1/l+l/n)$.

On the open box set a sorted coordinate tree to one by gauge changes. There are $r=4(l-1)l^3-l^4+1$ free edges with independent Haar reference measure. Write $X_e=\sqrt c\log U_e$ on these edges, zero on the tree, and $D$ for the oriented curl. It is injective on this subspace by simple connectivity and the tree condition. With $B=\log(2+b)$, the open partition has log
$$
   -\tfrac{3r}{2}\log c+
     \log\!\left(C_0^r\int_{\mathbb R^{3r}}e^{-\|DX\|^2/2}\,dX\right)
               +\widetilde O(l^4 b^{-1/6}) ,                       \tag{4}
$$
where $C_0$ is the Haar density at zero in exponential coordinates. To see the upper bound, compare the open integral to the periodic one of side $l$ by erasing the seam faces, at log cost $O(l^3B)$. In that periodic integral all internal face chords are at most $C B/\sqrt c$ with probability at least $1/2$ by the one-face bound. On this event drop all seam prices. In the tree frame each remaining edge has chord at most $C l B/\sqrt c$ by sorting the last step through a coordinate path using at most $4l$ faces. Thus
$$
    \max_p|\sqrt c(U_p-1)-(DX)_p|\le C l^2 B^2/\sqrt b ,
$$
viewing the linear term as imaginary. Because $\sqrt c|U_p-1|\le C B$, replacing $c(1-\operatorname{Re}U_p)$ by $|(DX)_p|^2/2$ costs $\widetilde O(b^{-1/6})$ per face. Haar log Jacobian errors are $O(l^2 B^2/b)$ per link. For the lower bound integrate on $\max_p|(DX)_p|\le C B$ in the Gaussian integral. This event has mass at least $1/2$ since $DX$ has orthogonal projection covariance. The same path sorting now gives $\|X\|_\infty\le C l B$ by linear telescoping. The same Taylor comparison applies there in the reverse direction. This proves (4). The determinant cancels between the two strengths, and $3r/(2l^4)=9/2+O(1/l)$, proving (3) in the direct range.

For a unit band vector $u$ use the probability $\nu_u$ on the path with density
$$
       |u(X_{-H})u(X_H)|/Z_u,\qquad
       1\ge Z_u\ge\langle u,P^{2H}u\rangle\ge e^{-2H\theta}.
$$
Its distance in $L^1$ from either $|u(X_H)|^2$ or $|u(X_0)|^2$ times the stationary law is $O(\sqrt{H\theta})$, by Cauchy–Schwarz and the spectral estimate for the two endpoint differences. The advantage of both exterior weights is that unbounded face moments can be estimated without paying a power of $b$ for moving an exterior state.

For a unit four-cell $c_0$ between the exterior times write $T_{c_0}=(b/4)\sum_{p\subset c_0}(1-\operatorname{Re}U_p)$, summing all 24 faces. The [single-cell transfer estimate, §1](external/yang_mills/LocalMagneticWilsonAlgebraInEverySlowState.txt) gives
$$
        \log\mathbb E_{\nu_u}e^{t T_{c_0}}
            \le 2H\theta+p_n((1-t)b)-p_n(b).                      \tag{5}
$$
Indeed insert the positive cell factor into one tick. Its transfer kernel is symmetric by time reflection. Repeating the same marked cell at each tick and taking even trace roots bounds the norm by the ratio on the right before the normalization $1/Z_u$, by the reflection argument just used. The unmarked Perron steps on both sides are contractions. With $t=1/2$ this yields bounded moments of $\sqrt b |1-U_p|$ of every fixed order. Jensen with $t=m^{-4}$ yields
$$
                     \mathbb E_{\nu_u}T_{c_0}
                                \le9/2+\widetilde O(m^{-4}).       \tag{6}
$$
All local changes of variables below are strictly between the exterior times.

## 3. Compact variations in a transported frame

Use a deterministic rooted tree in a local chart. Let $g_x$ be transport from the root to $x$ and $V_e=g_x U_e g_y^{-1}$ for a positive edge $e=(x,y)$. Write $Y_p^a=\sqrt b\,(\operatorname{Im}V_p)^a$. For each face $p$ in use, take on the lifted four-lattice a scalar one-cochain $\eta_p=d^*(G_m*\delta_p)$ with the truncated Green function of [B11](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/boundary/local.md#1-a-localized-test-for-a-gaussian-component). Write $\mathcal P$ for the orthogonal projection onto the closure of exact two-cochains on $\mathbb Z^4$. We use
$$
 \begin{gathered}
 \operatorname{supp}\eta_p\subset Q_{2m+2}(p),\qquad
       |\eta_p(e)|\le C(1+|e-p|)^{-3},\qquad
       \|\eta_p\|_1\le Cm,\quad\|\eta_p\|_2\le C,\\
 (d\eta_p)_p=1/2,\quad \|d\eta_p\|_2^2=1/2+O(m^{-4}),\quad
       \|d\eta_p-\mathcal P\delta_p\|_\infty\le C m^{-4}.
                                                                    \tag{7}
 \end{gathered}
$$
Here $Q_r$ uses sup radius. For completeness the Fourier multiplier of $\mathcal P$ away from frequency zero is $dd^*/\sum_i(2-2\cos p_i)$ by the exterior algebra identity. Its diagonal is $1/2$ by rank three and symmetry. The scalar Green function and its first two differences have bounds $C(1+|x|)^{-2-j}$ for $j=0,1,2$ by dyadic frequency decomposition and integration by parts. A smooth spatial cutoff at radius $m$, vanishing beyond $2m$, leaves the central coefficients exact and the tail of the second differences square summable with squared norm $O(m^{-4})$. The error is exact and has zero pairing with $\delta_p$, hence also with its projection. This proves (7).

Use a fixed unit imaginary color $a$ and change the links by
$$
         U_e(t)=g_x^{-1}\exp(t\,a\,\eta_p(e)/\sqrt b)\,g_x U_e .
$$
The frames here are frozen at the starting field. This is the Haar-preserving triangular change of [F12](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/filling/force.md). On a parent-to-child tree edge it uses only earlier edges for its multiplier. For reversed orientation it becomes a right multiplier using the parent frame. Nontree edges use just tree frames. Let $\mathcal V_p^a$ denote its derivative at zero and $Z_p^a$ the derivative of the full action including $b$. Then
$$
   \mathbb E_{\nu_u}[Z_p^a f]=\mathbb E_{\nu_u}[\mathcal V_p^a f],\qquad
   \mathbb E_{\nu_u}(Z_p^a)^2=
    \mathbb E_{\nu_u}\left.\frac{d^2}{dt^2} b\sum_q s_q(U(t))\right|_{0}.
                                                                    \tag{8}
$$
These follow by differentiating the integral of the changed test and the constant test, respectively.

Suppose every gauged link meeting the stencils and their incident faces satisfies $\|1-V_e\|_{L^2(\nu_u)}\le C r/\sqrt b$ and $r^2/b\le C m^{-4}$. In (8) the second derivative differs in expectation from $\|d\eta_p\|^2$ by $O(r^2/b)$. The derivative $\mathbb E_{\nu_u}\mathcal V_p^aY_p^a$ differs from $(d\eta_p)_p$ by the same order. Here the **same color** matters. The real trace with two inserted axes $a$ has zero first variation in any single imaginary link increment, by cyclicity and $a^2=-1$. The real parts of the link increments from one are quadratic in chord. Expanding about identity therefore costs a sum of squared chords per face, multiplied for the Hessian by at most $C\sum_{e\in\partial q}\eta_p(e)^2$. For the second assertion, taking the $a$ component inserts the other axis. Recomputing the transporting path after the change conjugates the face by a product of rotations about $a$, which preserves the $a$ component exactly. This proves the claimed cancellation for both derivatives.

Now sum $\mathbb E_{\nu_u}|Y_p^a-Z_p^a|^2$ over the 24 faces of a cell and the three colors. The first squares sum to at most $8\mathbb E_{\nu_u}T_{c_0}$ by $|\operatorname{Im}U|^2\le2(1-\operatorname{Re}U)$. The cross and last squares together contribute $-36+O(m^{-4})$ by (7) and (8). Whenever the same chart estimates apply on the cell, (6) therefore gives for each component
$$
             \|Y_p^a-Z_p^a\|_{L^2(\nu_u)}
                            \le\widetilde O(m^{-2}).               \tag{9}
$$

## 4. An arbitrary measured graph

Join the observed connected components into clusters by chaining endpoint distances at most $128m$ in the lattice one-norm. A cluster fits in a lift of diameter $O(sm)$ in every direction. There is no spatial wrap obstruction since $sm=o(n)$, including the neighborhoods used below. In each cluster take a spanning forest of the **observed** graph. Connect its components by shortest lattice paths and prune to a tree containing that forest. Extend to all vertices at one-distance at most $64m$ from the cluster by breadth-first attachment. The connecting paths lie in this neighborhood, since every point of a shortest path is within half its length of one end. The neighborhoods are disjoint. Root paths have length $O(sm)$. Every stencil centered on an observed loop filling below, including adjacent cells and their stencils, lies inside this chart. Paths and stencils stay strictly inside the exterior times.

Each gauged edge word is a product along a closed path of length $O(sm)$. A closed path of length $l'$ in a lift can be sorted by commuting steps in distinct directions using at most $(l')^2$ squares and then cancelling opposite steps. The chord of its holonomy is bounded by the sum of these face chords, by unitarity. Equation (5) therefore gives the hypothesis of (9) with $r=C(sm)^2$. Indeed $s\le m$, $m^{12}\le b$. Sorting uses only coordinates in the original time range of the path if directions are stably sorted, so the face estimates apply.

An observed edge outside the forest closes a fundamental cycle $j$ of length at most $s$ in its observed component. Write
$$
                     W_j=\sqrt b\,\operatorname{Im}V_j .
$$
Use the signed face chain $A_j$ from sorting this cycle, so that $\|A_j\|_1\le s^2$ and $\partial A_j$ is the cycle with coefficient one on its distinguished edge. Repeat the matrix $A$ on three colors. Denote by $D_0\le3s$ the resulting number of real coordinates. If $D_0=0$ all observed links on the forest just have Haar law by independent vertex gauges. Otherwise define $\Sigma=A\mathcal P A^\top$ **separately in each cluster**, with zero off-cluster blocks. Then
$$
                         \Sigma\succeq I/24 .                      \tag{10}
$$
Indeed for a real vector $v$ put $v_j$ on the distinguished edges and zero elsewhere to obtain a one-cochain $z$. Then $A d z=v$, and $\|dz\|_2\le\sqrt{24}\|z\|_2$. Pair $\mathcal P A^\top v$ with $dz$.

In a single cluster, $W_j$ differs from $(AY)_j$ in $L^1$ by $O(s^4 m^2/\sqrt b)$. To verify this, write the rooted loop as a product of the signed face corrections from sorting. Conjugators comparing their frames to the chosen tree are closed words of length $O(sm)$, including the initial path from the root to the observed component. Their chord norms in $L^2$ are $O((sm)^2/\sqrt b)$ as above. Multiplying by the scaled face chord in $L^2$ and summing costs $O(s^4m^2/\sqrt b)$. Replacing the imaginary part of the product by the sum costs $O(s^4/\sqrt b)$ since the product remainder is bounded by the sum of pairwise chord products. Reversal negates an imaginary part exactly. Consequently (9) gives
$$
       \mathbb E_{\nu_u}|W-AZ|_{\mathbb R^{D_0}}
        \le \widetilde O\!\left(s^{5/2}m^{-2}+s^{9/2}m^2/\sqrt b\right).
                                                                    \tag{11}
$$
For the first remainder in this display one needs a Euclidean vector estimate. Each coordinate error of the product and conjugator replacements also obeys the displayed coordinate bound in $L^2$, using fourth moments from (5) instead of second moments. Sum the squared coordinate bounds before taking the square root.

For each real output coordinate $i$ put $\mathcal D_i=\sum_p A_{ip}\mathcal V_p$ with color included, and write $M_{ij}=\mathcal D_i W_j$. Across clusters $M_{ij}=0$. On a rooted fundamental word all the tree links in the frozen frame are one. Only the distinguished edge can differ, by chord $O(s^2/\sqrt b)$ in $L^2$ since its unrooted cycle has length at most $s$. The first derivative of $W_j$ along $\mathcal V_p$ at the identity is the oriented circulation of $\eta_p$ around the word in the matching color, or zero in a different color. Its discrepancy is bounded by $C|1-V_j|\|\eta_p\|_1$, since the tree paths use each edge at most twice. This calculation differentiates the entire word, including the transporting path. Equations (7) and (10) now yield
$$
          \mathbb E_{\nu_u}\|M-\Sigma\|_{\rm HS}
             \le C\left(s^5/m^4+s^5 m/\sqrt b\right).               \tag{12}
$$
Indeed each entry pays at most $Cs^4/m^4$ for the truncated projection and $Cs^4m/\sqrt b$ for the nonconstant word. Here $\mathrm{HS}$ denotes the Hilbert–Schmidt norm.

## 5. From the force identity to a spectral upper bound

For a Borel test $|f|\le1$, smooth by an independent $N(0,\delta^2 I)$, $\delta=b^{-2}$, obtaining $f_\delta$. For $G\sim N(0,\Sigma)$ solve
$$
    \operatorname{tr}(\Sigma\nabla^2 v)-x\cdot\nabla v
                         = f_\delta(x)-\mathbb E f_\delta(G)
$$
by integrating minus the centered Ornstein–Uhlenbeck semigroup from zero to infinity. Uniformly in dimension,
$$
                  \|\nabla v\|_\infty\le C,\qquad
             \sup_x\|\nabla^2 v(x)\|_{\rm HS}\le C\log(2/\delta).
                                                                    \tag{13}
$$
Indeed at time $t$ the Gaussian acting on $f$ has mean $e^{-t}x$ and covariance $C_t=\delta^2 I+(1-e^{-2t})\Sigma$. Differentiating its density costs $e^{-t}/\sqrt{\lambda_{\min}(C_t)}$ for the gradient and $\sqrt2 e^{-2t}/\lambda_{\min}(C_t)$ for the Hessian in Hilbert–Schmidt norm. For the latter, testing against a symmetric matrix $B$ uses $\mathbb E(z^\top Bz-\operatorname{Tr}B)^2=2\|B\|_{\rm HS}^2$ for standard Gaussian $z$. Integrate using (10). Combining (8) on $\partial_i v(W)$ with (11)–(13) gives
$$
   |\mathbb E_{\nu_u} f_\delta(W)-\mathbb E f_\delta(G)|
      \le C\mathbb E_{\nu_u}|W-AZ|
        +C\log(2b)\mathbb E_{\nu_u}\|M-\Sigma\|_{\rm HS}
      \le\widetilde O(s^{5/2}/m^2).
$$
For the last inequality use $s^{5/2}\le m^2$ and $\sqrt b\ge m^6$.

Here are the details for removing the smoothing. Multiply the path density by a product over distinguished edges of smooth functions of $\operatorname{Re}V_j$, equal to one above $3/4$ and zero below $1/2$. This costs $O(s^5/b)$ in mass by the fundamental chord bound. Each coordinate derivative of the resulting subdensity of $W$ has $L^1$ norm at most $C$. In fact fix all original links except the associated distinguished edge. Neither the tree nor any other coordinate uses it. Its chart Jacobian and the cutoff cost $O(1/\sqrt b)$ in the scaled derivative after integration. Differentiating the action costs at most $C\sqrt b$ times the sum of incident face chords, integrable uniformly by (5). The exterior weights remain fixed. This proves the derivative assertion by integration against tests and marginalization. The corresponding Gaussian derivative bound follows from (10). Telescoping single-coordinate translations shows that dropping the smoothing costs $O(D_0\delta+s^5/b)$. Hence (11)–(13) give total variation convergence with the stated rate.

On the retained chart, the imaginary coordinates recover the whole distinguished links by the positive square root. Use this same reconstruction on $G$, assigning arbitrary links outside its chart. The map agrees on the true input except for the mass just bounded. In the tree frame the remaining observed edges are one. Restore all observed links with independent Haar vertex gauges, holding each cluster root fixed. This is the actual restoration law because vertex gauge transformations at the other tree vertices act freely and transitively on the tree coordinates, leave all tree-frame links fixed and preserve $\nu_u$. Thus the **raw** observed links under $\nu_u$ have a law within $\widetilde O(s^{5/2}/m^2)$ in total variation of a common law independent of $u$. By §2 this conclusion holds also with the exact density $|u(X_H)|^2$ or $|u(X_0)|^2$. The distance from the two-end law costs only $O(m^{-4})$.

For clarity, let $u,v$ be orthogonal unit band states. Push forward their squared densities and their off-diagonal product to the readings, using $X_H$ in the path case and $X_0$ in the cut case. Denote their densities by $q_u,q_v,q_{v,u}$ relative to the unweighted observation law. Polarize using the four unit states $(u\pm v)/\sqrt2,(u\pm i v)/\sqrt2$. With $\varepsilon=\widetilde O(s^{5/2}/m^2)$ this gives
$$
    \|q_{v,u}\|_1+\|q_v-q_u\|_1\le C\varepsilon,\qquad
                    |q_{v,u}|^2\le q_u q_v .
$$
On $q_v\le2q_u$ the quotient $|q_{v,u}|^2/q_u$ is at most $\sqrt2 |q_{v,u}|$. Elsewhere it is at most $2|q_v-q_u|$, with value zero assigned at $q_u=0$. Therefore
$$
          \left|\int F q_{v,u}\right|^2
                        \le C\varepsilon \int |F|^2 q_u .         \tag{14}
$$
Set $u=1$ and take the supremum over $v$ perpendicular to the vacuum, or use arbitrary $u$ and center $F$ in its own law. This proves (1) and the cut-band extension, including unbounded readings. The use of the off-diagonal density in (14) is essential for the relative norm.

## 6. A larger bound for filled cubes

For a full observed spatial cube of side $k$, or a spacetime cube of side $k$ in the same observation strip, put $a=3$ or $4$ respectively. The role of $s^{5/2}/m^2$ in (1) and (2) may be taken by
$$
                      k^{1+a/2}/m^2,\qquad k^{a+2}\le m^4 .       \tag{15}
$$
Here the direct range of $m$ is unchanged, and the sharper pressure range **for cubes** extends to $m\le b^{1/8}$. This rules out an unsuppressed fraction on a filled spatial cube of side $b^{1/60-\delta}$ directly, or $b^{1/10-\delta}$ under the sharper pressure input.

Use a coordinate tree on the enlarged stencil chart with root a corner of the observed cube. For a spatial cut take the time direction last so that the tree paths stay on the cut there. Every gauged edge in the enlarged chart has chord $O(m/\sqrt b)$ in fixed moment norms by sorting the single added step through later coordinate directions. Thus the curvature estimate (9) uses $r=C m$, valid even when $m^8=b$. For an observed distinguished edge the same argument costs $O(k/\sqrt b)$ and its filling uses at most $4k$ squares inside the observation. In this sorting the prefix before a swapped pair is a coordinate path. The conjugator for the exchanged square is therefore trivial in the tree frame up to a bounded number of incident links for a different orientation or base. The $L^2$ error replacing $W_j$ by the corresponding sum of $Y$'s is $O(k^2/\sqrt b)$ by the product estimate, as in [B22](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/boundary/variation.md#1-independent-coordinates-on-the-observation). In the derivative calculation the sum of $|\eta_p|$ along either rooted coordinate path is bounded by a constant by (7) and summability on a line. Also $d\eta_p$ agrees with $\mathcal P\delta_p$ throughout the observed region, since $k=o(m)$.

There are $O(k^a)$ coordinates. Consequently the two errors (11) and (12) now cost
$$
      \widetilde O(k^{1+a/2}/m^2+k^{2+a/2}/\sqrt b),
                          \qquad O(k^{a+2}/\sqrt b)
$$
respectively. The discarded chart mass is $O(k^{a+2}/b)$, and the smoothing loss is $O(k^a\delta)$. Since $\sqrt b\ge m^4$ and $k^{1+a/2}\le m^2$, all fit (15). The same polarization argument finishes the proof.

## 7. Verification boundary

Run `python3 -B scripts/wilson_spectral_upper.py` to reproduce the [finite record](data/wilson_spectral_upper.json). The checks use finite oriented lattice chains, exact arithmetic for the parameter losses, and a finite example of the sparse-reading versus aggregate distinction. They do not verify the four-dimensional integral estimates or infer a physical mass. In particular an upper bound relative to an unprepared source variance does not give one relative to the potentially much smaller variance after positive physical heat.

