# Low-energy Wilson states from the walls of spatial boxes

22 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [One color of links](WILSON_LOG_STRIP.md) · [Direction of transfer estimates](WILSON_TRANSFER_AUDIT.md) · [Arithmetic and matrix checks](scripts/wilson_wall_strip.py) · [Record](data/wilson_wall_strip.json)

## 1. The statement

The following is an analytic argument for review. Use stationary infinite time and the ordinary isotropic four-dimensional pure $SU(2)$ Wilson action on a periodic spatial cube of side $n$. Take $b\asymp\log n$ multiplying the plaquette price $d_p=1-\operatorname{Re}U_p$ in unit quaternion convention. Use the positive normalized transfer $P$ on invariant functions in the stationary cut space, as in [the single-color comparison](WILSON_LOG_STRIP.md#1-what-can-be-discarded). Write $q$ for its largest excited ratio.

Set
$$
     L=\lfloor b^{1/100}\rfloor,\qquad m=L^{35},\qquad
     N=\left\lceil 6L^2\log(n)/m\right\rceil,\qquad h=Nm.
$$
The powers serve to separate estimates. They give a very late asymptotic regime. Partition each spatial circle into integer intervals of lengths in $[L,2L]$, for example by merging a short remainder into the last interval. Take all products of three such intervals. Retain **only links lying in the walls** of the spatial boxes through the strip $[0,h]$. These are the spatial links tangent to a wall and the temporal links at wall vertices. A link crossing from the wall to the strict interior is hidden. The same link on two walls is recorded just once. Take the gauge orbit of this record $R$.

Let $U f=\mathbb E[f(X_0)\mid R]$. The claim is
$$
            \boxed{P^h\le U^*U+\varepsilon_n I,\qquad
                       \varepsilon_n\le n^{-3+o(1)}.}                \tag{1}
$$
This controls arbitrary states, with no $L^\infty$ bound. The observation occupies a fraction $O(1/L)$ of all links in the strip. Its total size is still $O(n^3h/L)$, which can exceed the size of one complete cut. The number of ticks $h\sim6L^2\log n$ is negligible in physical time at fixed spatial size.

For $D$ ticks per physical unit with $n\asymp D$, any unit state $f$ of spectral support in $-D\log P\le E$ satisfies
$$
 \mathbb E|f(X_0)-Uf|^2\le 1-e^{-Eh/D}+\varepsilon_n .
$$
For a unit state with $Uf=0$, the spectral weight at tick energies up to $1/(4L^2)$ is at most $n^{-3/2+o(1)}$. There is a direct energy interpretation. For the physical Hamiltonian $H=-D\log P$ and any unit state, Jensen's inequality for its spectral measure gives
$$
   e^{-h\langle H\rangle_f/D}\le\langle f,P^h f\rangle
           \le\|Uf\|^2+\varepsilon_n .
$$
In particular $\|Uf\|^2\le1/2$ forces $\langle H\rangle_f\ge(\log 2-o(1))D/h$, which diverges as the mesh is removed. On $\ker U$ the stronger bound is $(1/2-o(1))D/L^2$. This estimate is about states missed by this particular observation. It gives no positive floor for the mean energies of all centered states.

For two such wall records placed on $[-h,0]$ and $[s,s+h]$, at the **same** wall locations and with reversed time order for the first, their maximal correlation obeys
$$
       q^{s+h}-\varepsilon_n\le \rho_s\le q^s.                      \tag{2}
$$
These consequences follow exactly as in [the conditional expectation argument](WILSON_LOG_STRIP.md#4-concatenation-and-projection-onto-the-retained-record). Thus, even in the limit of vanishing observed fraction, any light states have to be visible in the walls. Equation (2) supplies no upper bound below one independent of the cutoff unless we can control their correlations.

## 2. A test on the observed walls

A run is one of the $N$ consecutive intervals of length $m$. In one spatial box call a run regular if there are gauge transformations of its boundary vertices that put all the observed links on its walls in times $1,\ldots,m-1$ of that run within chord distance
$$
                            \rho=L^{-26}
$$
of the identity. This uses only links with both endpoints in those times. The transformations can differ between boxes and runs. Existence is a measurable closed condition by compactness. Mark a record bad if some box has at least
$k=\lceil h/L^{38}\rceil$ irregular runs. In particular $k/N\to0$.

If every plaquette in the space-time box on times $1,\ldots,m-1$ has price at most $L^{-60}$, the run is regular. To see this choose one corner and fix the three-dimensional ordered coordinate tree on each time slice, joining the roots by temporal links. All tree variables become identity. Each remaining spatial edge is bounded in chord distance by the sum over $O(L)$ plaquettes by commuting the added step through the ordered path. Each remaining temporal edge uses a strip along the same ordered path at consecutive times, again of length $O(L)$. For a noncommuting group one sums distances by the triangle inequality and invariance under multiplication and conjugation. Even the coarser bound $C L^2\sqrt{2L^{-60}}$ is less than $\rho$ eventually. Restrict the transformations to the walls. Thus every irregular run supplies a high-price face. No choices of gauge are needed to identify a failure event.

### An elementary bound on sets of marked faces

The following weaker version of the [marked-face inequality](WILSON_RG_EXIT_AUDIT.md) suffices here. It uses only the coordinate axes. On a rectangular torus of periods at least four and for any specified set $F$ of faces,
$$
    \log\mathbb E\exp\left((b/8)\sum_{p\in F}d_p\right)
                                    \le C|F|\log(2+b).             \tag{3}
$$
Choose one incident unit four-cell per face and mark the union of the chosen cells. Multiply the density for each marked cell by $\exp[(b/8)\sum_{p\subset{\rm cell}}d_p]$. Marking each cell once dominates the desired factor. A face is in four cells, so the modified coefficients are at least $b/2$.

Here are the details of the averaging. Assign one fourth of each original plaquette weight to each incident unit cell, with that cell's extra factor if marked. Along any axis, the product contributed by a single layer of cells has identical static multipliers on its two ends. Its crossing coefficients are nonnegative. The transfer for that layer is positive trace class by the tensor power expansion and gauge projection as in [the axial argument](WILSON_RG_EXIT_AUDIT.md#2-repeating-one-layer-and-choosing-a-signed-vertex). Trace Hölder bounds the partition by the geometric mean of the partitions obtained by repeating each layer throughout that axis. Repeat in the other three axes. The result is a mixture in the log of the fully marked and fully unmarked partitions with marked weight equal to the fraction of marked cells. For $V$ sites the log ratio of those partitions is at most $CV\log(2+b)$, since the fully marked integral is at most one and restricting all links to a cap of radius $(1+b)^{-1/2}$ lower bounds the unmarked integral by $\exp[-CV\log(2+b)]$. This proves (3).

Glue $2j$ bad-record kernels in time. In each slab select a box with $k$ failures and one witness face per failure. There are at most $n^3(C L^3 h)^k$ choices per slab and the selected faces are disjoint across runs and slabs. From (3), exponential Markov and the [even-power argument](WILSON_SLAB_TRUNCATION.md#3-from-repeated-slab-events-to-operator-norm), the norm of the bad part of $P^h$ is at most
$$
 \eta_n=n^3(C L^3h)^k\exp\left[k\left(C\log(2+b)-b L^{-60}/8\right)\right]
                                                        =n^{-\omega(1)}.   \tag{4}
$$
Indeed $b\asymp L^{100}$, $h\asymp L^{102}$ and $k\asymp L^{64}$. The negative term has order $L^{104}$ compared with $\log n=O(L^{100})$. The event is invariant under reversing time and the constant is independent of $j$.

## 3. Fixed walls and axial coordinates

Condition on the observed wall links as actual arrays. Both endpoint readings are gauge invariant. Independent changes of spatial frame at all wall sites and times can be extended to the entire field and preserve this conditional calculation. Thus the conditional means of these readings agree with the ones given the orbit. Every plaquette with a hidden link belongs to a single spatial box. Consequently before inserting the two endpoint weights the conditional transfer splits as a product of kernels over boxes. Coupling by the stationary Perron weights at the two ends is unrestricted.

Fix one box of side lengths $l_1,l_2,l_3\in[L,2L]$ with coordinates starting at zero. On a regular run apply a boundary change of frame as in §2, extending it arbitrarily inside. Fix the interior gauges separately at each time. Set the positive 1-edges from $x_1=0$ through $x_1=l_1-2$ to identity in every column with $0<x_2<l_2$, $0<x_3<l_3$. The resulting forest has precisely one parent link per interior vertex. By successive Haar translations its frames integrate out, leaving product Haar on the remaining spatial variables and the temporal links at interior sites. This uses the actual integration over the temporal links. Fixing them all to identity as well would be invalid. At an internal junction between two kernels one may use common original spatial variables since the kernel in either gauge pulls back to that space. Cross ratios are unchanged by this choice.

Write $S_t$ for the sum of prices of spatial faces in the box at a time $t$, and $J_t$ for the temporal faces between $t$ and $t+1$. Known wall faces may be included. Let $U$ denote any link after this gauge choice. Whenever the corresponding wall links are within $\rho$,
$$
 \begin{array}{ll}
  |1-U|\le C L^2(\rho+\sqrt{S_t}) &\text{on spatial links at }t,\\
  |1-U|\le C L(\rho+\sqrt{J_t})  &\text{on temporal links at }t.
 \end{array}                                                       \tag{5}
$$
For a spatial link in direction 2 or 3 transport it to the lower 1-wall using the width-one strip. Up to height $l_1-1$ all the axial edges used are either fixed to identity or known boundary edges, so the cost is at most $CL(\rho+\sqrt{S_t})$. For the remaining last axial links, move in direction 2 to its lower wall. Each step uses one face, one tangential upper-wall link and one link controlled by the preceding strip. The resulting $O(L)$ steps give the stated bound. A temporal link uses a width-one strip down to the lower 1-wall with the fixed axial links at the two times.

### Concentration in the interior, uniformly in both end configurations

In a regular run use a window with $2W$ steps, $W=L^{30}$, lying entirely in the regular times. Pin the spatial configurations on both end cuts arbitrarily. Minimize total price $S$ consisting of the $J_t$ for all steps and the $S_t$ on strictly interior cuts. Filling all unknown links by identity gives
$$
            \min S\le C L^3(1+W\rho^2)\le C' L^3 .
$$
Only the two steps meeting the arbitrary pins need the full cost per face. In any configuration of price at most $\min S+L^{-16}$ choose two interior cuts in the first and last quarters, respectively, with $S_t\le C L^{-27}$ by averaging. On these cuts (5) makes every spatial edge $O(L^{-23/2})$ from identity. Keeping these two cuts, refill the open interval and its temporal links by identity. Its new price, excluding the two fixed spatial actions, is at most
$$
             C L^3(W\rho^2+L^{-23})=O(L^{-19}).
$$
The previous price on that interval is at most the new price plus $L^{-16}$ by near-minimality. Hence at the middle cut and adjacent steps (5) gives distances at most $O(L^{-6})$. In the exponential chart $U=\exp(v)$ of imaginary quaternions this lies strictly inside the cube $|v_i|\le L^{-4}$ in each coordinate for all large $L$.

Uniformly over the pins, the conditional probability of exceeding $\min S+L^{-16}$ is at most
$$
           \exp[-b L^{-16}+C L^{33}\log b]\le \exp[-L^{84}/2].
                                                                    \tag{6}
$$
For the denominator restrict each of $O(L^3W)$ Haar variables to a chord ball of radius $1/b$ about a minimizer. Each has measure at least $c_0 b^{-3}$, and the action $bS$ increases by at most $C L^3W$ since each link occurs in only a bounded number of faces. For the numerator use the total probability Haar volume one. This calculation needs neither strict convexity away from the chart nor regularity of the minimizer.

In the length-$m$ kernel keep a central segment from time $W+2$ to $m-W-2$. Restrict all its spatial cuts including these two ends, and every intervening hidden temporal link, to the chart cube. At fixed arbitrary initial and final spatial arrays, condition on window endpoints to apply (6) at each target time, then use a union bound over times. The resulting kernel $K_{\rm res}$ and the unrestricted kernel $K$ obey pointwise
$$
             (1-\zeta) K\le K_{\rm res}\le K,\qquad
             \zeta=Cm\,e^{-L^{84}/2}.                              \tag{7}
$$
Only the internal segment was restricted. Its two outer pieces can include completely arbitrary endpoint fields.

## 4. Convexity and a covariance estimate on the restricted segment

Fix the first and last spatial cuts of this segment within their chart cubes. On the product of remaining cubes write $V$ for $b$ times the price minus the log Haar Jacobians. For constants independent of the lengths and endpoints,
$$
               c_1 b L^{-3} I\le V''\le C_1 b I .                 \tag{8}
$$
To verify this, linearize at the identity with all prescribed links there. Extend variations by zero on the walls, the fixed forest and both end cuts. For additive Lie-algebra edge values $a$, let $F_{ij}$ be the oriented additive curl in a face. The Hessian quadratic form of the price is $\sum |F_{ij}|^2$. On each cut write $A(x_2,x_3)$ for the last axial variable, zero on the transverse boundary. Use ordinary unnormalized sums of squares.

* For $j=2,3$, every variable in direction $j$ at height at most $l_1-1$ is the sum of preceding $F_{1j}$ on the column up to orientation. This follows from telescoping because the lower wall and intervening 1-edges have zero variation. Its whole array has squared norm at most $l_1^2\sum |F_{1j}|^2$. The same argument controls temporal links by $F_{10}$.
* Summing $F_{12}$ through the full column leaves the forward difference of $A$ up to sign, since the tangential variations vanish at both ends. Cauchy–Schwarz gives $\|\partial_2 A\|^2\le l_1\sum |F_{12}|^2$. Telescoping from the lower 2-wall adds a factor $l_2^2$ to bound $\|A\|^2$.

Together these give $\|a\|^2\le C L^3\sum |F|^2$. The reverse upper bound on the curl quadratic form is uniform by bounded incidence. On the cubes each face Hessian differs from its value at identity by $O(L^{-4})$ by smoothness in a fixed compact chart, including the prescribed links. Each row meets a bounded number of entries, so the same bound holds in operator norm. The negative log Haar Jacobian adds a bounded block diagonal Hessian. This proves (8) for large $L$. The Hessian is block tridiagonal when spatial variables at $t$ and temporal links starting at $t$ form one block.

### Weighted covariance inside a product cube

Here are details for hard boundaries. Write $\mu$ for the probability proportional to $e^{-V}$ on the cube. Suppose $g,f$ are smooth functions whose gradients use respectively the left and right end blocks, at block distance $d$. Then
$$
      |\operatorname{Cov}_\mu(f,g)|
       \le \frac{2 L^3}{c_1 b}\exp(-d/L^2)
                  \|\nabla f\|_{L^2(\mu)}\|\nabla g\|_{L^2(\mu)}.   \tag{9}
$$
Use the mean-zero weak Neumann solution of
$\mathcal L u=-\Delta u+\nabla V\cdot\nabla u=g-\mu g$. At each finite dimension the density and reciprocal are bounded, so existence follows by the Poincaré inequality on the rectangle and the energy inner product. The weak equation tested with $e^V$ times ordinary test functions gives the Neumann Laplacian with right side $g-\mu g-\nabla V\cdot\nabla u\in L^2$. Expanding in product cosines gives $H^2$ convergence of the cosine truncations, since the squared Laplacian eigenvalue controls the sum of squared second-derivative multipliers.

Take diagonal weights $w_i=e^{r_i/L^2}$ with $r_i$ the block distance to the support of $\nabla g$. Write $W_0=\operatorname{diag}(w_i)$. Integration by parts gives
$$
 \int \nabla g\cdot W_0^2\nabla u\,d\mu
  =\int\left[\sum_{i,j}w_i^2 u_{ij}^2+
                     (W_0^2\nabla u)\cdot V''\nabla u\right]d\mu .
$$
Indeed first pair $\mathcal L u$ with $\sum_i w_i^2(-u_{ii}+V_i u_i)$ for each cosine truncation. In differentiating the equation the boundary term vanishes because $u_i$ is zero on faces normal to $i$, and its normal derivative is zero on the other faces. Pass to the limit in the two second-order expressions in $L^2$ and integrate once against $g-\mu g$. This avoids a regularity assumption at cube corners.

The symmetric part of $W_0 V'' W_0^{-1}$ differs from $V''$ only on neighboring time blocks, by a multiplier of magnitude at most $\cosh(L^{-2})-1$. Its operator norm difference is at most $2 C_1 b(\cosh(L^{-2})-1)=O(b L^{-4})$, by bounding each of the two shifted block diagonals. Hence the last integral is at least $(c_1 b/(2L^3))\|W_0\nabla u\|_2^2$. Use Cauchy–Schwarz on the left, then apply the weak equation to $f$, paying $e^{-d/L^2}$ on its gradient. This proves (9).

## 5. From the chart back to the original operator

For the restricted central kernel $C(x,y)$ with endpoints fixed inside the cubes, differentiate $\log C$ in a unit direction at each end. The mixed derivative is the covariance of the two first derivatives of the exponent. There is no direct mixed derivative because the end layers are separated by more than one tick. The two gradients entering (9) are supported within one step of the respective ends and have norm at most $C_2 b$ by bounded incidence and smoothness. The separation is at least $m-2W-8$. Integrating the mixed derivative over two chords of the endpoint cubes, whose diameters are polynomial in $L$, gives
$$
       \Omega(C)\le \operatorname{poly}(L,b)
                          \exp[-(m-2W-8)/L^2].
$$
Here $\Omega$ is the supremum of the log cross ratio in [§3 of the strip argument](WILSON_LOG_STRIP.md#3-forgetting-an-endpoint-in-a-clean-run). Integrating any positive kernels on the left and right cannot increase that diameter, by integrating the cross-ratio inequality. By (7),
$$
 \Omega(K)\le\Omega(C)-2\log(1-\zeta)
                         \le \exp[-(1-o(1))m/L^2] .              \tag{10}
$$
This holds for all endpoints of the original regular run. It does not condition the endpoint distribution on successful restriction.

Even on an irregular run the log cross ratio is at most $CbL^3$, by varying a single end in the first temporal plaquettes and canceling its single-end factors. On a good record at least $N-k$ regular runs are available after reserving one run in each box. By the [cross-ratio contraction](WILSON_LOG_STRIP.md#4-concatenation-and-projection-onto-the-retained-record), the log diameter of the product over boxes is bounded by
$$
       Cn^3 b L^3\,\exp[-(1-o(1))(N-k)m/L^2]
                                   \le n^{-3+o(1)}.
$$
The $o(1)$ in (10) is uniform. We used $W/m\to0$, $m/L^2\to\infty$, $k/N\to0$, $h/L^2\sim6\log n$ and $\log b=o(\log n)$. The arbitrary stationary weights on the two ends cancel in the cross ratio. The good conditional means and (4) now prove (1) by the same decomposition as for a single color.

The result concerns one observation under the **original** stationary Wilson law. Correlations carried by the entire wall history can survive this argument. The required estimate on these correlations at fixed positive physical time, uniformly as the physical box grows, is unproved.

The [periodic version](WILSON_WALL_BIT.md) tests a fair binary question under field and pressure hypotheses. The [finite label construction](WILSON_WALL_SAMPLING.md), [displacement comparison](WILSON_WALL_SHIFT.md) and [pressure identities](WILSON_PRESSURE_WALL.md) address the stationary record.

Run `python3 -B scripts/wilson_wall_strip.py` for checks of the powers, axial curl matrices and weighted comparison. The checks reconstruct 46,000 free coordinates by integer linear combinations of axial face curls in 256 small boxes and test 57 weighted Hessian matrices. They do not certify the analytic argument.
