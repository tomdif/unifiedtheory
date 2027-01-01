# Quadratic signals across the first Wilson buffer

[Four boxes](WILSON_BUFFER_GAP.md) · [Price truncation](WILSON_SLAB_TRUNCATION.md) · [Corner obstruction](WILSON_PATCH_EXIT.md) · [Marked cells](WILSON_MARKED_RECTANGLES.md)

The absence of invariant linear modes does not suffice for the four-box test. Here is a quantitative obstruction in the actual conditional Wilson law. It involves typical exterior data and bounded, color-invariant observations. The estimates below use a finite list of changes of variables instead of comparing the entire box with a Gaussian law.

## 1. Result and range

Use the first $(3,65,65,65)$ box of the [buffer test](WILSON_BUFFER_GAP.md#1-concrete-target), with time first, cell width $d$ and coefficient $b$ multiplying each price $1-\operatorname{Re}U_f$. Use an ordinary rectangular Wilson torus with minimum period $n\ge65d+4$. Suppose
$$
             d\to\infty,\qquad d^7/b\to0,\qquad \log b=O(n).
                                                                    \tag{1}
$$
With probability tending to one over the exterior, conditional expectation between the two cuts on centered functions has at least **2,001,000 singular values above $1/8$**. The largest correlation using the invariant scalar probes below has lower limit in probability at least
$$
                 \frac{1}{4\cosh^2(\pi\sqrt3/65)}>0.248 .           \tag{2}
$$
These probes have no linear term in the centered Gaussian modes used in the proof. All choices of frame and offsets are functions of a single cut and the prescribed exterior.

The result also holds for the exclusive ends of the trimmed boxes of [slab truncation §4](WILSON_SLAB_TRUNCATION.md#4-combining-this-with-the-four-open-box-tests), with integer trim $R=o(d)$, $R\ge1$. In both geometries it survives any change of the joint law tending to zero in total variation, in the precise subspace sense of §6. This includes the allowed positive factors whenever the violation probability tends to zero.

The window (1) is **much smaller in cell width** than $d\asymp D$ for $b$ of order $\log D$. Section 5 gives a finite diagnostic at arbitrary $d,b$ for when the Gaussian signal must break down. The calculation gives neither a massless mode on the physical sequence nor a disproof of the buffer test there.

The companion analysis *The lowest singlet of an open Wilson box and the coupling needed to join two boxes* in `../yang_mills_mass_gap/results/OpenWilsonBoxSingletAndTheCouplingNeededToJoinTwoBoxes.txt` treats a free spatial boundary and an infinite time axis. The present observable concerns two interior cuts with fixed Dirichlet walls and both time caps present. In particular the relevant Gaussian correlation includes a bridge factor.

## 2. Coordinates and Wilson moment bounds

Use the closed box $Q=[0,T]\times[0,L]^3$ in lattice steps. In the original geometry $T=3d,L=65d$. The free edges have at least one strictly interior endpoint. In the trimmed geometry translate the base coordinates by $1-R$ on each axis and set
$$
                  T=3d-2R+1,\qquad L=65d-2R+1 .
$$
The free edges then have strictly interior **base**. This drops from the original free-edge convention exactly the incoming positive edges from lower walls to strictly interior vertices. Denote the dropped set by $J$, taking $J=\varnothing$ in the original geometry. Every plaquette incident to a free or dropped edge is contained in $Q$. In both cases record tangent edges at
$$
                        t_1=d,\qquad t_2=T-d .
$$
In the trimmed case these are at original base times $d+R-1,2d-R$, in opposite exclusive ends. Any dropped edges used are known from the exterior.

In this proof all moment bounds without explicit conditioning use the ambient Wilson law. For every coordinate rectangle of sides $s,t$ smaller than the corresponding periods,
$$
              \mathbb E|1-U_{s,t}|^2\le C st/b .                   \tag{3}
$$
The unit-square case follows by the [rectangular marked-cell proof](WILSON_MARKED_RECTANGLES.md#2-moment-on-a-rectangular-torus). For unequal periods use the actual volume $V$ in that proof. The number $3V(1-1/l)$ of retained crossing faces on an axis of length $l\ge n$ against $3V+1$ non-tree links gives a log moment $O(1+(\log b)/n)$.

Here are details of the extension to rectangles. Read along the $t$ axis of period $N$. Let $K$ be the ordinary positive transfer, and $C$ the same transfer carrying a real four-dimensional quaternion vector between the two spatial endpoints $x,y$ separated by $s$. In each time step insert the orthogonal map $R_h q=h_x q h_y^{-1}$ using the temporal links $h$. This transfer is positive semidefinite. Indeed before the magnetic half multipliers it is the product of the positive one-link convolutions tensored with identity, times the orthogonal projection
$$
                  f(V)\longmapsto\int R_h f(V^{h^{-1}})\,dh ,
$$
where $(V^h)_{ij}=h_i V_{ij}h_j^{-1}$. The projection commutes with the convolutions by common gauge invariance of their kernels. Positivity of a single kernel $e^{b\,x\cdot y}$ follows from the tensor powers. The magnetic multipliers are identical on both sides.

Let $A$ multiply a scalar function by the unit quaternion of the straight spatial path from $x$ to $y$. The mean real rectangle trace is
$$
          W(s,t)=\operatorname{Tr}(K^{N-t}A^* C^t A)/
                                     \operatorname{Tr}K^N .
$$
Indeed the two open paths are paired by the quaternion inner product after the temporal transports. In the two eigenbases this is an average of $u^t$ for $u\ge0$ with probability weights $\lambda_i^N|A_{ji}|^2/\operatorname{Tr}K^N$, where $u$ is the charged eigenvalue divided by $\lambda_i>0$. Zero uncharged rows vanish for $t<N$, and $A$ is an isometry. Thus $1-W(s,t)\le t(1-W(s,1))$ by the tangent inequality at one. Interchanging axes gives (3).

**A frame visible on each cut.** Use spatial axis 1 as height and $w=(t,x_2,x_3)$ as the three other coordinates. Gauge the lower and upper height walls by the same ordered coordinate paths from their respective origins. Join the two origins along the height column at $w=0$. At each intermediate height use the path to the lower endpoint followed by its height column. These paths define a tree whose edges become identity. All wall-vertex paths use only boundary edges. At a cut, the remaining transports use only edges of that cut. Use $u_e$ for the resulting links.

Every link in a direction other than 1 has
$\||u_e-1|\|_2\le C\sqrt{d/b}$. On either height wall, appending an edge to an ordered path and moving it into order uses a bounded number of width-one rectangles of lengths $O(d)$. At intermediate heights there is one additional such rectangle to the lower wall. All height links below the last step are identity. On that last step $\||u_e-1|\|_2\le Cd/\sqrt b$, by the at most three rectangles between the lower and upper coordinate paths. These bounds use (3), the triangle inequality and invariance of chord under conjugation. In particular for
$B_f=\sum_{e\in f}|u_e-1|$,
$$
 \|B_f\|_2\le C\sqrt{d/b}\ \text{except on }O(d^3)\text{ faces},
 \qquad \|B_f\|_2\le Cd/\sqrt b\ \text{on every face}.              \tag{4}
$$

## 3. The spatial modes and their two times

Let $\mathrm d$ denote the additive signed difference on vertices or curl on edges of $Q$, with adjoint for counting measure. For each $p\in\{1,\ldots,10\}^3$ put
$$
 k_i=2\sin(\pi p_i/(2L)),\quad S_i(x)=\sqrt{2/L}\sin(\pi p_i x/L),
 \quad C_i(x)=\sqrt{2/L}\cos(\pi p_i(x+1/2)/L).
$$
Choose two orthonormal vectors $v$ perpendicular to $k$. Each gives a real spatial edge array
$$
                  a_i(x)=v_i C_i(x_i)\prod_{j\ne i} S_j(x_j).
$$
Here $x$ is the base and $C_i$ uses $0\le x_i<L$. The 2,000 arrays are orthonormal by the elementary sine and cosine sums. They vanish tangentially on the spatial boundary and have zero divergence at interior vertices, since the sine gradient is $k_i C_i$ and its adjoint sends $C_i$ to $k_i S_i$ on interior sites. Their spatial curl-adjoint-curl on interior edges equals $|k|^2 a$. Indeed the $ij$ curl coefficient is $k_i v_j-k_j v_i$ times the two cosines and remaining sine. Taking the adjoint gives $(|k|^2v_j-k_j k\cdot v)$ times the basis for component $j$, also on edges normal to a spatial wall.

Write $G$ for the inverse of $-\Delta_{\rm time}+|k|^2$ with Dirichlet endpoints $0,T$. With $\alpha=2\operatorname{asinh}(|k|/2)$,
$$
 G(s,t)=\frac{\sinh(\alpha\min(s,t))\sinh(\alpha(T-\max(s,t)))}
                   {\sinh\alpha\,\sinh(\alpha T)} .
$$
This follows by the second-difference recurrence and the unit jump at $t$. For each mode, each $t=t_1,t_2$ and each of three unit color vectors form a four-dimensional edge array $A_i$, indexed now by the full choice $i$. Its spatial part at time $s$ is $a\,G(s,t)/\sqrt{G(t,t)}$ in that color, and its time component is zero. It vanishes tangentially on every boundary. On all edges having an interior endpoint, including incoming edges, $\mathrm d^*\mathrm d A_i$ equals $a/\sqrt{G(t,t)}$ on the chosen cut and zero elsewhere. The time component vanishes by spatial divergence. Boundary edges may have extra coefficients.

We need to change variables without changing the chosen frame. Add a vertex gradient to $A_i$ by taking the potential at height $h$ equal to minus the sum of its height components from $0$ through $h-1$ in that column. The potential vanishes on **every** wall since $\sum_{x=0}^{L-1}C_1(x)=0$. Denote the resulting array by $H_i$. It vanishes along axis 1 and on all boundary edges. Its curl is unchanged, and
$$
 \|H_i\|_\infty\le C/d,\quad \|\mathrm d H_i\|_\infty\le C/d^2,
 \qquad \|\mathrm d^*\mathrm d A_i\|_{\infty,\text{interior edges}}\le C/d^2 .
                                                                    \tag{5}
$$
Indeed $G(t,t)\asymp d$, $|G(s,t)|\le Cd$ and the first time differences are bounded. The spatial basis and its differences have size $O(d^{-3/2})$ and $O(d^{-5/2})$. Thus the height sum of the transverse or time differences of the height component is $O(1/d)$, as claimed.

Put $x_e=\sqrt b\,\operatorname{Im}u_e$ and take the vector of cut observations
$$
            Z_i=\langle\mathrm d H_i,\mathrm d x\rangle
                =\langle\mathrm d^*\mathrm d A_i,x\rangle .       \tag{6}
$$
All terms beyond the one cut come from boundary edges fixed by the exterior. This uses the full box in the additive calculation even in the trimmed case. Changing the original links by a site gauge transforms the three components of each mode by a common root rotation, so all their dot products are invariant.

The matrix $\Sigma_{ij}=\langle\mathrm d H_i,\mathrm d H_j\rangle$ has unit diagonal. Its only off-diagonal entries pair the two times of the same mode and color, with value
$$
 r_p=G(t_1,t_2)/\sqrt{G(t_1,t_1)G(t_2,t_2)}
      =\frac{\sinh(\alpha d)}{\sinh(\alpha(T-d))}.
                                                                    \tag{7}
$$
Indeed the added gradients drop out, and one may pair the cut sources with $A_j$ since the latter vanishes on boundary edges. In the original box $r_p=1/(2\cosh(\alpha d))$. In both cases $r_p\to1/(2\cosh(\pi |p|/65))$.

## 4. Conditional Ward identities

Write $S$ for the sum of Wilson prices on the whole torus. For an array $H_i$ first use the derivative $D_i$ of left multiplication of $u_e$ by $\exp(\tau H_{i,e}/\sqrt b)$ on all its nonzero entries. The frame paths use only boundary and height links so remain fixed. In original variables this is a product of Haar-preserving translations conditional on the frame links. Denote by $D_i^J$ the same operation restricted to $J$ and put $\partial_i=D_i-D_i^J$. This last derivative moves only free links. Conditional on the exterior $E$, Haar integration gives
$$
      \mathbb E_E[\partial_i F]=\mathbb E_E[F\,\partial_i(b S)] . \tag{8}
$$
All functions differentiated below are smooth on finite products of spheres.

For each fixed $i,j$, in the ambient Wilson law we claim
$$
     \mathbb E|\partial_i(b S)-Z_i|+
     \mathbb E|\partial_i Z_j-\Sigma_{ij}|=o(1) .                   \tag{9}
$$
To see this first use $D_i$. On each positive plaquette let $P_f$ be its ordered product in the chosen frame. Expansion of the four factors gives
$$
 |\sqrt b(P_f-1)-(\mathrm d x)_f|\le C\sqrt b B_f^2,\qquad
 |\sqrt b\,D_iP_f-(\mathrm d H_i)_f|\le C d^{-1}B_f .
$$
Imaginary vectors are included in the quaternions. The real part of a link minus one is quadratic in its chord. For the derivative replace the other factors and the differentiated link multiplier by identity, using (5). These are global bounds by telescoping, without a small-field restriction. Using $1-\operatorname{Re}P_f=|P_f-1|^2/2$, (3) and (4),
$$
\begin{aligned}
 \mathbb E|D_i(bS)-Z_i|
 &\le C\sum_f\left(\sqrt b\,d^{-2}\mathbb E B_f^2+
                 d^{-1}\|\sqrt b(P_f-1)\|_2\|B_f\|_2\right)\\
 &\le C(d^3+d^{7/2})/\sqrt b .
\end{aligned}                                                       \tag{10}
$$
The sum runs only over $Q$. For $D_iZ_j$ use the second form of (6). The derivative of $x_e$ differs from $H_{i,e}$ by at most $|H_{i,e}||u_e-1|$. Only $O(d^3)$ non-height edges on the cut enter. Their coefficients are $O(d^{-2})$, giving error $O(\sqrt{d/b})$ in mean. Omitting the incoming derivatives adds $O(d^{-1})$ since only $O(d^2)$ cut edges are dropped.

The missing score $D_i^J(bS)$ requires a separate estimate. Let $h$ be $H_i$ on incoming edges and zero elsewhere. Its curl is $O(d^{-2})$. For clarity, across an incoming face the two incoming edges of a given direction have coefficients differing by $O(d^{-2})$, with coefficient zero for a tangential boundary edge. This follows from the explicit formula for $H_i$. Tangential differences of $A_i$ are $O(d^{-2})$, and those of the potential gradient use height sums of second differences of its height component. Spatial or mixed differences have size $O(d^{-3})$ before summation. For two time differences there can be a larger jump at the source time, but **the incoming direction and the transverse difference are distinct**, so two time differences are never needed. Equivalently at a face meeting just one lower wall, the opposite tangential link of the full array on the first inner layer has size $O(d^{-2})$ by its zero boundary value and its first normal difference. At intersections apply the incoming-edge argument separately in each direction.

Use integration by parts now under the full **unconditioned** Wilson law to get
$$
 \mathbb E|D_i^J(bS)|^2=\mathbb E (D_i^J)^2(bS)
          \le C\left(d^{-1}+d^3/b+d/\sqrt b\right).               \tag{11}
$$
Indeed only $O(d^3)$ faces enter. The squared first derivative of $\sqrt b P_f$ costs $C(d^{-4}+d^{-2}\mathbb E B_f^2)$ per face. The term pairing $P_f-1$ with the second derivative costs at most $C/(d^2\sqrt b)$ since $|(D_i^J)^2 P_f|\le C/(bd^2)$. Use the larger of the bounds in (4) throughout. Equations (10)–(11) prove (9) under (1). No estimate on the conditional law of one dropped link was used.

For a fixed sublist of coordinates let
$$
 \Delta(E)=\sum_i\mathbb E_E|\partial_i(b S)-Z_i|
             +\sum_{i,j}\mathbb E_E|\partial_i Z_j-\Sigma_{ij}| .
$$
Then $\Delta(E)\to0$ in probability by (9). Apply (8) to $e^{\mathrm i s t\cdot Z}$, $0\le s\le1$. Its conditional characteristic function $\varphi(s)$ satisfies
$$
 |\varphi'(s)+s(t^T\Sigma t)\varphi(s)|
 \le\sum_i |t_i|\mathbb E_E|\partial_i(bS)-Z_i|
    +s\sum_{ij}|t_i t_j|\mathbb E_E|\partial_i Z_j-\Sigma_{ij}| .
                                                                    \tag{12}
$$
Integrating from zero to one costs at most the integral of this right side since $t^T\Sigma t\ge0$. Thus on any sequence of exteriors with $\Delta(E)\to0$ the vector converges weakly to the centered Gaussian with the limiting covariance in (7). In particular all bounded continuous test expectations converge in probability. The number of coordinates can be large, but it is fixed throughout the limit.

## 5. A finite diagnostic at any coupling

Choose one polarization of $p=(1,1,1)$ with both times and all three colors, giving six coordinates. Call their two triples $X,Y$. Whenever $r_p\ge0.49$ and
$$
                         \Delta(E)\le10^{-4},                     \tag{13}
$$
the two bounded invariant readings $f(X),f(Y)$ with $f(x)=\exp(-|x|^2/2)$ have conditional correlation above $1/8$. This statement uses (8) and (12) only. It imposes no relation between $b$ and $d$. The bound on $r_p$ holds in the original box since $\alpha d\le\pi\sqrt3/65$.

Indeed integrate (12) over independent centered Gaussian frequencies of variance one for the chosen triple, or variance two to obtain $f^2$, and zero on unused coordinates. Use variance one on all six for $f(X)f(Y)$. Each of the five moments differs from its Gaussian reference by at most $2\Delta(E)$ since $\mathbb E|t_i|\le\sqrt2$ and $\mathbb E|t_i t_j|\le2$. The reference moments are
$$
        2^{-3/2},\qquad 3^{-3/2},\qquad (4-r_p^2)^{-3/2}
$$
for the mean, second moment and joint product, by Gaussian integration. The last is above $0.137$ at $r_p=0.49$ and increases with $r_p$. Hence the actual covariance is at least $0.012-0.0006$, and both variances at most $0.068+0.0006$, giving the claim. The scalar comparisons follow by squaring positive numbers.

Thus passing the unmodified test requires a definite failure of this six-coordinate approximation. Large score residuals alone give no upper bound on correlations. In particular the loss of the small factor $d^{7/2}/\sqrt b$ cannot establish passage to a massive regime.

## 6. Many color singlets and perturbations of the law

In the limiting Gaussian law, write $X_a,Y_a$ for the two color triples of mode $a$, with $a$ now ranging over the 2,000 choices of frequency and polarization. Within either cut the triples are independent standard Gaussians. Across the cuts the cross covariance is $r_a I_3$ on each matching mode and zero otherwise. Consider the following centered functions on the first cut and their counterparts on the second,
$$
          (|X_a|^2-3)/\sqrt6,\qquad X_a\cdot X_c/\sqrt3\quad(a<c).
$$
These are orthonormal at each end. Their cross matrix is diagonal with entries $r_a^2$ and $r_a r_c$, by independence and the scalar Gaussian fourth moment. All entries exceed $0.132$ since
$$
    \min_a r_a^2=\frac1{4\cosh^2(10\pi\sqrt3/65)}>0.132 .
$$
Similarly the largest entry is (2). For example the decimal inequalities follow using $\pi<22/7$, $\sqrt3<1.733$ and the hyperbolic cosine series through degree eight with the tail bounded by twice its next term at these arguments below one.

For the actual readings clip each of these functions to $[-M,M]$ and center at the actual conditional means. At fixed $M$, bounded continuity gives convergence in probability of the two covariance matrices and the cross matrix to their clipped Gaussian counterparts. As $M\to\infty$ those three matrices tend to the two identities and the displayed diagonal matrix by $L^2$ convergence. The dimension is fixed, so convergence also holds in operator norm. For large enough fixed $M$ the two Gram matrices are invertible with probability tending to one. Multiplying the cross matrix on both sides by the corresponding inverse square roots gives a compression between orthonormal families. Its smallest singular value exceeds $1/8$ with probability tending to one by continuity. Min–max gives the claimed count $2000\cdot2001/2$. Taking arbitrary fixed accuracies in the largest diagonal test gives (2). Each clipping is even under joint sign reversal, so no linear Gaussian component has been retained.

For a changed law $\nu$ with $\|\nu-\mu\|_{\rm TV}=o(1)$ relative to the ambient Wilson law $\mu$, keep the same geometric exterior and the same bounded functions. For the full interior conditioned on the exterior,
$$
   \int \|\mu(\cdot\mid E)-\nu(\cdot\mid E)\|_{\rm TV}\,d\nu_E(E)
                                \le2\|\mu-\nu\|_{\rm TV}.
$$
Insert the intermediate law with exterior $\nu_E$ and interior kernel $\mu(\cdot\mid E)$ and apply the triangle inequality and marginal contraction. Thus every one of the fixed finitely many Gram entries still has the required limit in probability for $\nu_E$. Use the new conditional means. This proves the same lower bound for the finite compression, even without compactness of the changed conditional operator. When the tested records are the exclusive ends, they contain the selected free portions of the cuts, so enlarging the records cannot reduce this lower bound.

In particular removing rare large-price histories, or dropping color-linear signals while keeping all invariant readings, cannot make the proposed tests pass in (1). At physical widths the unresolved issue is to estimate the nonlinear Wilson response over a much longer distance. The short-distance Ward calculation does not control it.
