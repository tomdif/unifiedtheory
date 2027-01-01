# Coulomb gauge moments on open patches larger than the fourth root of the coupling

29 December 2026 · Proof for review · [Fourth-norm gauges](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md) · [Midpoint law](WILSON_MIDPOINT_DOMINATION.md) · [Final average](WILSON_LAST_SMOOTHED_CURVATURE.md)

## 1. Estimates

Take the ordinary periodic four-dimensional $SU(2)$ Wilson law with half-trace coefficient $b=B^2$, $g=1/B$, $B\to\infty$. For definiteness use cubes of side $n\ge b$. Let $Q$ be an open cube of $L\asymp B^{7/10}$ vertices per side, using all its internal bonds. Take $\epsilon=1/1000$. Use $O_p(c)$ to denote an $L^p$ norm bound $C_p c$, for each fixed finite $p\ge1$. A negligible event has probability $O_N(B^{-N})$ for every fixed $N$.

Outside a negligible event one may choose a gauge on $Q$ with
$$
 U_e^{C}=\exp(g a_e),\qquad D^*a=0,\qquad \max_e |a_e|<B^\epsilon,
 \qquad F_f=B\operatorname{Im}U_f^{C}.                             \tag{1}
$$
Here $D$ is the open vertex difference (head minus tail), and logs are imaginary quaternions. The representative in the fourfold enlarged sup bound is unique up to common conjugation. Use an independent Haar common rotation of the frames. Set variables to zero off the chart when needed. We obtain, uniformly also for sites near the walls,
$$
                         a_e=O_p(1),\qquad F_f=O_p(1).             \tag{2}
$$

A scale-$s$ test in $k$ dimensions, $1\le s\le L$, has deterministic coefficients supported in a box of side $C s$, bounded by $C s^{-k}$, with first differences at most $C s^{-k-1}$, within the grid of available sites of the specified type. Its constants are fixed. For the link estimate in (3) take the support at distance at least $c s$ from the boundary. For an orientation $\mu\nu$ one may also take a three-dimensional test of its faces with the base coordinate $\mu$ fixed. With four-dimensional tests otherwise, we have
$$
 F(w_s)=O_p(s^{-3/2}+gB^{2\epsilon}),\qquad
 a(w_s)=O_p(s^{-1/2}+gB^{2\epsilon} L).                             \tag{3}
$$
All statements hold for finitely many types and fixed translated stencils. In the interior the fixed-offset joint limit of $F,a$ is the Gaussian curl and its transverse potential specified in §6. The sharper $o(g)$ estimate needed at the largest scale for $F$ is in [the next argument](WILSON_LAST_SMOOTHED_CURVATURE.md).

## 2. Open-grid operators

Write $d$ for the curl and $\Delta_j$ for the positive open Hodge Laplacian on $j$-forms. Use
$$
 J_0=\Delta_0^\dagger D^*,\qquad \Pi=I-DJ_0,\qquad T=d^*\Delta_2^{-1},
 \qquad Td=\Pi .
$$
All spatial norms are counting norms unless explicitly normalized. We recall the [open grid estimates](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates) and the [mixed difference estimate](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#2-an-open-grid-estimate). With $K_m(x,y)=(1+|x-y|)^{-m}$ in grid units, the kernels of $T,J_0$ are bounded by $C K_3$, and one further difference by $C K_4$ where the neighboring cells exist. In particular each has row and column sums $O(L)$ in absolute value. The operators $D J_0$ and $T\partial^*$ have row and column sums $O(\log(2L))$, where $\partial^*$ is the free divergence between neighboring face bases of one fixed type, in any one direction. For this last assertion each interior bond subtracts two columns of $T$. The corresponding estimates in three dimensions use $K_2,K_3$ respectively.

These bounds follow by odd extension in the directions of a cell and even extension in its complementary directions, with the reflected locations on the appropriate edge or vertex grid. On the doubled torus the single-difference inverse Laplacian has symbol with derivatives of order $j$ bounded by $C_j |p|^{-1-j}$ off zero, and an extra difference gains one power. Summation by parts on dyadic frequency rings gives $C_{m}r^{d-1}(1+r|x|)^{-m}$ in dimension $d$ at frequency radius $r$ for a single difference. For the last bounded number of modes use the direct sum. The reflected kernel has only boundedly many images at distances at least the original separation up to a bounded grid shift. We also use
$$
 \|T f\|_p\le C_p\log(2L)\|f\|_{p_*},\qquad
              1/p_*=1/p+1/4,\qquad p>4,                          \tag{4}
$$
by the $\ell^{4/3}$ kernel bound and Young's inequality. The logarithmic power here is rounded up.

## 3. First Coulomb representative

By [the fourth-norm bound (1)](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#1-a-bound-without-logarithms) there is a representative with scaled principal logs $x$ satisfying $\|x\|_4=O_p(L)$. On the event $\|x\|_4\le LB^{\epsilon}$, of negligible complement, rotate it by $\exp(g\zeta_y)$ with vertex mean of $\zeta$ zero. In scaled logs the result is
$$
                x-D\zeta+E(\zeta),\qquad
                \zeta=J_0(x+E(\zeta)).
$$
The equation imposes zero divergence. In $\|D\zeta\|_4\le C\log(2L)\|x\|_4$ we have $\|\zeta\|_\infty\le C\log(2L)\|D\zeta\|_4$ by the row $\ell^{4/3}$ bound. Taylor expansion of the logarithm of the product, with $E=0$ if $x_e=D\zeta_e=0$, gives Lipschitz bound $C g\log^2(2L)\|x\|_4$ for $E$ in the gradient norm into $\ell^4$. In detail, the derivatives in $D\zeta_e$ cost $Cg(|x_e|+|\zeta_y|+|\zeta_z|)$, those in a joint endpoint shift cost $C g(|x_e|+|D\zeta_e|)$. Use the sup bound for that shift. Since $D J_0$ costs at most another logarithm, the equation is a contraction into the indicated ball for a sufficiently large fixed constant and large $B$. In particular
$$
                     \|a\|_4=O_p(L\log(2L)).
$$

To verify uniqueness in the sup region of (1), suppose $h_y e^{g a_e}=e^{g a'_e}h_z$ on $e=yz$. By the product expansion
$$
       D h_e=g(h_y a_e-a'_e h_y)+O(gB^\epsilon |D h_e|).
$$
Indeed the difference of exponentials after conjugation is comparable to the difference of small arguments. Pair with $D h$ in real coordinates. The terms replacing $h_y$ by its constant mean in the leading expression vanish by the two divergences. Poincaré on the open cube bounds the remaining terms by $C g L B^\epsilon\|D h\|_2^2$. Thus $h$ is constant. This proof works also on three-dimensional open cubes at any sup threshold $B^\delta$ with $g L B^\delta\to0$.

## 4. From counting norms to a uniform chart

Use the two parity masks of [the three-dimensional construction](WILSON_SQUARE_ROOT_GAUGE_MOMENTS.md#3-three-dimensional-inverses-with-some-links-reserved). For orientation $\mu\nu$ take time $\mu$. On each crossing test the $\nu$ links of one parity in a spectator coordinate, using the other $\nu$ links and both spectator directions as untested. Write $b_x$ for a frame minimizing the sum of fourth powers of chords on the untested normalized midpoint links. These are the links from the [conditional midpoint law](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on), with the old slice left unchanged. Use fresh auxiliaries for each application. For one step let $X$ be the measured scaled imaginary face in this frame, zero off the mask, on the three-dimensional grid of face bases of sizes $(L-1,L,L)$. Every deterministic linear form in $X$ is sub-Gaussian with variance proxy its squared Euclidean norm, by that law. No independence between steps is needed. Write
$$
 J=D_3\Delta_{0,3}^{\dagger} X,\qquad X=D_3^*J+\bar X .
$$
Here $D_3$ is on the base grid, $\bar X$ is its spatial mean, and the formulas apply by color. Each $J$ entry is $O_p(1)$ since the squared row sums of the three-dimensional $K_2$ kernel are bounded. Each $\bar X$ is $O_p(L^{-3/2})$.

Let $O$ rotate from this frame to the current one on the old slice. Over all crossings of the box,
$$
                          \|D_3 O\|_4=O_p(g L\log(2L)).
$$
Indeed in the current frame each untested midpoint differs from the old link by at most its crossing chord plus $g$ times the normal noise norm, with bounded constant after normalization. The fourth norm bound follows from the old $\|a\|_4$ and the [one-face moments](WILSON_ANGULAR_DEFECTS.md#3-exponential-moments-for-the-change-of-weight). The minimizing frame costs no more, so the same bound holds for their relative gradient on untested links. Complete every missing $\nu$ slot by stepping once to the opposite parity in the chosen spectator, taking the parallel slot and returning. There is bounded congestion also at the boundary, by choosing an inward step there.

Rotating $D_3^*J$ and bringing the rotation inside the divergence gives an error bounded at each base by a sum of neighboring $|D_3O||J|$. The rotated measured fields sum over the two masks to $F$. On the other hand
$$
                   a=T F+g T R,\qquad |R_f|\le C\sum_{e\in f}|a_e|^2
$$
by the local product expansion and $D^*a=0$. For $p>4$, $\|J\|_p=O_q(L^{4/p})$ and the repeated mean costs $O_q(L^{4/p-3/2})$ for every fixed $q$, by the individual moments. Apply the bounds in §2. The divergence term costs $O_q(L^{4/p}\log(2L))$, and the mean term costs $O_q(L^{4/p-1/2})$. The rotation errors cost at most $C_p\log(2L)\|D_3O\|_4\|J\|_p$ by (4), with the finite sum over masks and orientations understood. The last term in the display costs $C_p g\log(2L)\|a\|_4\|a\|_p$, which is absorbed on the initial good event of §3. Hence
$$
                         \|a\|_p=O_q(L^{4/p}\log(2L)).
$$
Choose $p$ arbitrarily large and then apply arbitrary fixed moment orders $q$. This gives the maximum claim in (1), also with any smaller fixed positive exponent. Truncations of quantities of polynomial size on negligible sets do not change these estimates. All choices can be made measurably, for example by a compact minimizing selection for the initial gauge and the unique small representative modulo the common rotation thereafter.

## 5. A frame controlled pointwise

Use the same two masks, now choosing a different frame determined solely by the untested normalized midpoint links. Complete their spatial cube by the three-link detours above. Choose the logarithmic Coulomb representative with sup norm below $B^{2\epsilon}$ in scaled logs if it exists, using an arbitrary measurable fallback otherwise. This choice is made from the midpoint data alone. In the current four-dimensional frame of (1) the completed links have scaled logs $M$ with maximum at most $B^\epsilon$ outside a negligible set, using the smaller exponents at the end of §4 and the individual noise and face bounds. The time transport in a midpoint brings the new link to the old endpoints, so this statement uses just a single spatial gauge on the midpoint cube.

Write $J_3=(D_3^*D_3)^\dagger D_3^*$ now on the full spatial **vertex** grid for this gauge choice. The three-dimensional equation of §3, in the sup gradient norm, has a solution with
$$
 \|D_3\zeta\|_\infty\le C B^\epsilon\log(2L),\quad
 \|\zeta\|_\infty\le C L B^\epsilon\log(2L),\quad
 \|D_3\zeta-D_3J_3 M\|_\infty\le C g L B^{2\epsilon}\log^3(2L). \tag{5}
$$
Use the sup Poincaré bound from path lengths and the logarithmic cost of $D_3J_3$ for the same contraction. Adjust by a common rotation on this step, by uniqueness, so $O=\operatorname{Ad}_{\exp(-g\zeta)}$ on the base grid. This adjustment may depend on the full field. It preserves the norms of scalar-coefficient three-vector sums of $X$ and of $J$ entries. Only those norms are used after the adjustment. In particular we do not condition a sub-Gaussian inequality on the new rotation.

For a scale-$s$ test on this step subtract $O$ at a fixed point of its support. The constant part of the sum of $w_s O X$ costs $O_p(s^{-3/2})$. On the support the difference in $O$ is at most $C s g B^{2\epsilon}$ by (5). Its pairing against $\bar X$ costs $O_p(gB^{2\epsilon})$. In the remaining term use $X-\bar X=D_3^*J$ on the base grid and sum by parts. The first differences of the weight cost $O(s^{-4})$, while those of $O$ cost at most $C g B^{2\epsilon}$. Using the bounded moments of $J$ proves the first assertion of (3) on the step. This uses free differences with no external bond at the edge. Adding at most $C s$ steps, each with weights smaller by a factor $s$, proves the four-dimensional assertion.

## 6. The potential and its local limit

Apply $T$ to $F$ on dyadic annuli about a given link, using smooth cutoffs in grid coordinates that sum to one and changing scale by factors of two. The portion of radius $r$ is a sum of a bounded number of scale-$r$ tests times $O(r)$, by §2. Its norm in each fixed moment is bounded by
$$
                      C_p(r^{-1/2}+r g B^{2\epsilon}).
$$
The nonlinear term $gT R$ costs at most $C g L B^{2\epsilon}$ on the good event. Summing gives (2) with tail at radii at least $s$ bounded by the second right side of (3).

For $a(w_s)$ the kernel $w_s T$ away from distance $C's$ from the support center has the same annulus bounds. On the near region its entries are at most $C s^{-3}$ by the row sum of $K_3$ through radius $O(s)$. Its first differences cost $C s^{-4}$. In the unreflected convolution move the difference to the extended-by-zero smooth weights, using their interior support. For images in the open-grid formula the near singularity is separated by $c s$ from the weights, so the $K_4$ bound suffices. This proves the second bound in (3).

Take centers whose distance from the walls tends to infinity. The [local curl limit](WILSON_SPARSE_LINKS.md#6-fixed-windows-without-any-pressure-assumption) gives the joint Gaussian limit of the scaled imaginary parts transported into one frame by fixed paths. The short transports in (1) tend to identity in every moment, and the free common rotation gives exactly the rotation-invariant version of that law. This also follows from the fixed-window Haar variation and mean exhaustion in [the local calculation](WILSON_LOCAL_GAUSSIAN.md#3-one-ward-identity-for-all-windows) using the [direct mean](WILSON_MEAN_DIRECT.md). For the potential, take a fixed-radius truncation of $T$. Its entries tend to those of the infinite inverse curl $T_\infty=d^*\Delta_2^{-1}$ by reflection and Fourier sums. The remainder just estimated tends to zero with the truncation radius in the iterated limit. Thus the joint limit is $(F_\infty,T_\infty F_\infty)$, where the three colors of $F_\infty$ are independent centered Gaussians with covariance the projection onto the closure of finite curls. The infinite convolution on this Gaussian is well defined by square summability of each inverse row. Convergence holds in all fixed joint moments. In particular every restriction to a spatial coordinate plane has no spectral atoms, since the full joint covariance symbol has integrable entries and the restriction integrates out frequencies.

