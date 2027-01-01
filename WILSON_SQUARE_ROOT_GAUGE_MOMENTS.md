# Uniform gauge moments on open cubes through side order square root of beta

29 December 2026 · Finite Wilson argument for review · [Planar estimate](WILSON_PLANAR_GAUGE_SPARSITY.md) · [Periodic consequence](WILSON_GLOBAL_QUATERNION_GAUGE.md) · [Rotation capacity](WILSON_SHARP_GAUGE_CAPACITY.md) · [Checks](scripts/wilson_gauge_moment_checks.py)

The [earlier path construction](WILSON_OPTIMAL_GAUGE.md#1-statement-in-one-common-gauge) gives high spatial moments in probability and the sharp mean-square limit in a common frame at fixed positive limiting side in square-root units. Here we use a transverse curvature estimate to control expectations of powers of the minimum fourth norm uniformly over the stated range of smaller cubes as well.

## 1. A bound without logarithms

Let $Q$ be an embedded open cube of $s$ vertices per side in the four-dimensional periodic $SU(2)$ Wilson measure, with periods larger than $2s+2$, coefficient $\beta\ge1$ multiplying half the trace, and unit quaternion links. Use counting norms on the cube. With $A_Q=\min_g\|U^g-1\|_4$, $U^g_{xy}=g_x U_{xy}g_y^{-1}$, for any fixed $D<\infty$ and $1\le p<\infty$ we claim
$$
 \boxed{\displaystyle
             (\mathbb E A_Q^p)^{1/p}\le C_{p,D}\,s/\sqrt\beta
                             \qquad (s\le D\sqrt\beta).}            \tag{1}
$$
At $s\asymp\sqrt\beta$ this is a bounded-moment result. It does not assert that a perturbative chart covers the entire probability.

The main changes from the [disjoint-exception estimate](WILSON_PLANAR_GAUGE_SPARSITY.md) are the use of a connected three-dimensional graph of untested links, a variational gauge, and an overlapping cover with a bounded number of children. Only ordinary moments are sought here. No conditioning on an energy-weighted root is used.

## 2. An open-grid estimate

On the four-dimensional cube let $D_0$ denote the vertex gradient and $d$ the link curl. Use $T=d^*\Delta_2^{-1}$ with the open cochain Laplacian on faces. Then
$$
 Td=I-\operatorname{proj}_{\operatorname{im}D_0},\qquad
 \|T\|_{2\to4}\le C,\qquad \|T\|_{4\to4}\le Cs .                    \tag{2}
$$
Also, on the array of faces of a fixed orientation, let $\partial^*$ be the free divergence between neighboring bases in any one coordinate (using just bonds with both faces present). Then
$$
                            \|T\partial^*\|_{4\to4}\le C.            \tag{3}
$$
For (2) use [the open inverse](WILSON_COULOMB_BOX_LAW.md#2-open-cube-linear-estimates), the projection identity for $dT$ and the [link Sobolev bound](WILSON_OPEN_CUBE_GAUGE.md#1-uniform-estimates-in-the-counting-norms). The last bound of (2) follows also from the first norm bound and the number of faces.

Here are details of the uniform singular integral estimate (3). Reflect the vertices evenly across the half-integer end planes, and oriented edges oddly with zero straddling edges, to side $2s$. Use the edge convention in the two axes of a face, the vertex convention in the others. These extensions commute with the open cochain operations. For a divergence in a vertex coordinate use odd reflection of the bond input. In an edge coordinate the face array in that coordinate has $s-1$ entries, followed in the reflection by a zero, the negative reversed array and a zero. Extend the input bonds evenly between the reversed entries, with zero on both bonds touching each inserted zero. The periodic difference then gives precisely the desired odd extension of the divergence. These extensions have bounded $\ell^p$ norms for every $p$.

On the torus the resulting operators are finite sums of translates of two differences times the inverse scalar Laplacian with constants omitted. Their $\ell^2$ norms are bounded by the Fourier symbols. The convolution kernels $K$ satisfy
$$
   |K(x)|\le C(1+|x|)^{-4},\qquad
       |K(x+e)-K(x)|\le C(1+|x|)^{-5}
$$
in periodic distance, uniformly in the side. For details, split the multiplier into smooth annuli of radii $r$ decreasing by factors of two down to the mesh, with a smooth remaining piece away from zero and a final bounded number of modes. The symbol of two differences divided by $4\sum_j\sin^2(\xi_j/2)$ has derivatives of order $a$ bounded by $C_a r^{-a}$ there, multiplied by $r$ for the additional difference. Each annulus contributes at most $C_N r^{4+i}(1+r|x|)^{-N}$ for $i=0,1$. This follows by counting modes, then taking $N$ summations by parts in a frequency coordinate of largest spatial displacement. A mesh difference costs $C/(sr)$ per order, and the divisor from summation by parts has size at least $c|x|/s$. The final modes obey the same bound at $r\asymp1/s$ directly. Summing with $N>5$ gives both assertions.

For completeness these estimates imply weak type $(1,1)$ with a uniform constant. At height $\lambda$ above the global mean of $|f|$, bisect the grid rectangles to their singletons, splitting each nontrivial axis as equally as possible. Select maximal descendants with mean above $\lambda$. Their total size is at most $\|f\|_1/\lambda$ and their means are at most $C\lambda$ by the bounded parent ratio. After replacement by averages the good part has squared norm at most $C\lambda\|f\|_1$, so use the $\ell^2$ bound. Outside fixed enlargements of the selected rectangles, each zero-sum remainder costs at most $C$ times its $\ell^1$ norm in output $\ell^1$. Subtract the kernel at the rectangle center and sum the first-difference bound times the diameter at larger distances. The enlargements have bounded volume ratio because the rectangles have bounded aspect. Smaller heights are automatic. This works also for the adjoint. To obtain strong type $p=4/3$, split $f$ at modulus $\lambda$ into its larger and smaller parts, use weak type one and strong type two respectively at height $\lambda/2$, then integrate $p\lambda^{p-1}d\lambda$. The two integrals cost $C\sum |f|^p$ since $1<p<2$. Duality proves (3).

## 3. Three-dimensional inverses with some links reserved

For one orientation $\mu\nu$ take $\mu$ as time in [the midpoint bound](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on). On each step in $Q$, split the $\nu$ slots by parity in one other coordinate $\rho\notin\{\mu,\nu\}$. Use two tests, one for each parity, each reserving the complementary $\nu$ slots and all links in the other two directions as untested. For one test minimize the total fourth power of unit-link chords on the untested normalized midpoint links of the spatial cube. Write $b$ for the resulting frame. All measured $\nu$ slots use this same frame. It can be chosen measurably by compactness. For example successively restrict the compact set of minimizing gauges to the first intersecting closed ball in finite covers of radii tending to zero. The intersection tests are measurable by taking minima on fixed compact subsets for each finite choice.

On the grid of face bases on this step, of sizes $(s-1,s,s)$, write $X=\operatorname{Ad}_b\operatorname{Im} U_{\mu\nu}$ at the measured bases and put zero at the others. By the one-step bound, every deterministic linear form in this array is sub-Gaussian with variance proxy its squared Euclidean norm divided by $\beta$. The underlying time links may be gauged to one on this step with the initial vertices unchanged. Use the initial frame for the coefficients. No joint moment assertion between the two tests or between steps is required.

With $D$ the free gradient of this three-dimensional grid and $L=D^*D$, write
$$
         J=DL^\dagger X,\qquad H=s\Pi_{\rm const} X,\qquad
                               X=D^*J+s^{-1}H .                    \tag{4}
$$
All Euclidean row norms of these two maps are bounded absolutely. For $H$ this is $s/\sqrt{(s-1)s^2}$, for $s\ge2$. For $J$ the cosine basis bound is $C s^{-1}\sum_{0<|n|\le 2s}|n|^{-2}\le C$ for the **squared** norm, by the same difference estimate as in [the planar calculation](WILSON_PLANAR_GAUGE_SPARSITY.md#4-the-transverse-inverses) in one more dimension.

Let $X_Q$ now denote the sum of the following counting $\ell^4$ norms, across all steps of the cube and the finitely many tests and orientations. Include $J,H$, all discrepancies of the untested normalized midpoints from the old links, and all face chords of the cube. Use independent midpoint auxiliaries for the tests. For every fixed $p<\infty$, $p\ge1$,
$$
                         \|X_Q\|_{L^p}\le C_p s/\sqrt\beta .        \tag{5}
$$
Indeed every entry has fixed moments at that scale without $s$, by the linear estimate, the [face tail](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and the Gaussian midpoint law. For $p\ge4$ apply the triangle inequality in $L^{p/4}$ to fourth powers over $O(s^4)$ entries. Smaller moments follow at $p=4$.

## 4. The variational gauge

Use a minimizer $g$ for $A=A_Q$ and set $q_e=U_e^g$, $a_e=\operatorname{Im}q_e$, $\omega_e=|q_e-1|$. Stationarity at the vertices gives
$$
                       D_0^*(\omega^2 a)=0.                        \tag{6}
$$
Indeed differentiating $\omega^4=4(1-\operatorname{Re}q)^2$ gives opposite multiples of $\omega^2 a$ at the two ends. If $A\le1$ then $|a_e|^2=\omega_e^2(1-\omega_e^2/4)\ge3\omega_e^2/4$. Thus
$$
      \tfrac34 A^4\le\langle\omega^2 a,a\rangle
                =\langle\omega^2 a,T da\rangle\le A^3\|T da\|_4 .   \tag{7}
$$
This does not require a logarithmic chart.

For one test compare the two frames using $O_x=\operatorname{Ad}_{g_x b_x^{-1}}$ on the initial slice. On the untested bonds the sum of fourth powers of the differences of $O$ is at most $C(A^4+X_Q^4)$ after summing the steps. This follows exactly as in [the frame comparison](WILSON_PLANAR_GAUGE_SPARSITY.md#5-a-deterministic-improvement-of-a-preliminary-gauge), using minimality on the untested graph. Every missing $\nu$ bond admits a three-bond detour in that graph. Step once in $\rho$ to the other parity, use the parallel bond, and step back. Choose the negative $\rho$ direction if necessary to stay inside. The detours have bounded edge congestion. Thus the estimate holds for all differences of $O$, including the ones used in (4).

Rotate (4) by $O$ and move the rotation inside each divergence using the value at one end. The resulting error has $\ell^2$ norm at most $C(A+X_Q)X_Q$ by Hölder. Sum the two parities, so the rotated left side gives the whole curvature of $U^g$ on the step. The imaginary part of each face equals the additive curl of $a$ up to quadratic chord errors of total $\ell^2$ norm at most $C A^2$. This follows by expanding the four factors about one, using the conjugate on a reversed edge. Equations (2)–(4) and (7) give, for $0<A\le1$,
$$
              A\le C_1(X_Q+X_Q^2+A^2).
$$
Consequently for some fixed $\delta>0,C_2<\infty$,
$$
                   A_Q\le\delta\quad\Longrightarrow\quad
                                    A_Q\le C_2 X_Q .               \tag{8}
$$
The case $X_Q>1$ is immediate by the premise. A small preliminary gauge suffices.

## 5. Entering the small range by reflection

For $s\ge8$ cover the cube by the 16 products of left and right intervals of length $q=\lceil2s/3\rceil$ in each coordinate. For an absolute $C_3\ge 2$ there is a deterministic inequality
$$
                            A_Q\le C_3\max_{Q'} A_{Q'}              \tag{9}
$$
over these children. To join two rectangles differing along one axis take their gauges $g_1,g_2$. On the overlap the vertex map $H=g_1g_2^{-1}$ has ordinary differences bounded by the sum of the two link chords, by inserting the common link between endpoints. Extend $H$ over the rest of the second rectangle by repeated reflection in that axis. Each original overlap edge is copied at most a bounded number of times since the overlap has width at least $s/3$ vertices. Replace $g_2$ by $H g_2$. The gauges agree throughout the overlap. Every link of the union belongs to one rectangle and in the second the extra chord cost is at most $|D_0 H|$. Taking fourth norms and repeating in the four axes proves (9). No choice of logarithm of a transition is used.

Stop the tree at $s<8$. For terminal cubes use a coordinate tree to obtain $A_Q\le C X_Q$ directly, since each generator loop has a bounded filling by faces. Include these face chords in the terminal data.

Let the original side be $s$. At depth $d$ the descendants have sides at most $(4/5)^d s$, since $\lceil2m/3\rceil\le4m/5$ at $m\ge8$ (check $8,9$ separately if desired). Define
$$
         W=\max_{d,Q'\ {\rm at\ depth}\ d}(9/8)^d X_{Q'} .
$$
Take all auxiliaries on one probability space, with no need for independence across cubes. By (5), for all sufficiently large fixed $r$,
$$
           \mathbb E W^r\le C_r(s/\sqrt\beta)^r
                             \sum_{d\ge0}[16(9/10)^r]^d .
$$
In particular arbitrary fixed positive moments have the corresponding bound by increasing $r$ first.

Choose $c>0$ small so that $C_3 C_2 c\le\delta$, increasing $C_2$ to include the terminal case. If $W(8/9)^d\le c$, induction upwards from the leaves gives $A_{Q'}\le C_2 X_{Q'}$ throughout the subtree at that depth, by (9) then (8). At shallower levels apply (9) alone, with the terminal estimate for early leaves. Taking the first such $d$ thus yields
$$
           A_Q\le C W(1+W)^\kappa,\qquad
                      \kappa=\log C_3/\log(9/8).
$$
This also holds if that depth exceeds the tree height. Apply the moment estimates for $W$ with $s/\sqrt\beta\le D$ to prove (1).

## 6. Size of the result

The order $s/\sqrt\beta$ cannot be improved in ordinary fourth moment uniformly for $s\ge2$. Every face chord is bounded by the sum of its four edge chords in any gauge. Hence the sum of fourth powers of face chords is at most $C A_Q^4$. Conditionally on three edges and all other links but the fourth, the fourth edge has spherical tilt at most $6\beta$. The mass of a prescribed cap of chord radius $c/\sqrt\beta$ is at most $C c^3$ by the cap volume and the bound $C(1+6\beta)^{3/2}$ on its density. Taking $c$ sufficiently small gives a lower fourth moment $c'/\beta^2$ on the face chord. There are at least $c''s^4$ faces.

The proof supplies the [global periodic estimate](WILSON_GLOBAL_QUATERNION_GAUGE.md) and a [matching scale for the gauge rotation cost](WILSON_SHARP_GAUGE_CAPACITY.md). In particular a small gauge in the sense of (1) is compatible with a large total action.

