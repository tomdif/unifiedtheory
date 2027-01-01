# Conditional variance on paths, loops and separated junctions

30 December 2026 (New York) · Analytic argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Crossing two paths](WILSON_CHAIN_BRIDGE.md) · [Physical ball test](WILSON_SHRINKING_BALL.md#3-a-sufficient-test-with-equal-mean-link-energies) · [Reduction of the full test](WILSON_NETWORK_COMPRESSION.md)

## 1. Bounds and hypotheses

Use a finite ordinary isotropic periodic four-dimensional $SU(2)$ Wilson lattice, periods at least eight, half-trace coefficient $b$. Choose a deterministic set $S$ of positive links. Its **induced graph** joins two links precisely when they occur on a common plaquette, regardless of their orientations. A junction is a vertex of degree three. Let $\omega$ denote the links outside $S$, $P_S$ averaging over $S$ given $\omega$, and $Q_i=1-P_{\{i\}}$. For a fixed exterior write $M_S(\omega)$ for the least constant in
$$
       \operatorname{Var}_\omega h\le M_S(\omega)
                               \sum_{i\in S}\|Q_i h\|_{2,\omega}^2 .
$$
This uses one update per free link per unit time. All bounds are independent of the number of connected components, including when there is just one. No symmetry of $h$ is needed.

**Arbitrary exteriors on paths.** For any disjoint union of induced paths, of arbitrary lengths,
$$
 \boxed{\displaystyle
     M_S(\omega)\le C(1+b)^{10}\log(2+b)\,e^{9b/2}.}                 \tag{1}
$$
This also holds with cycles longer than the cutoff in §2. For a single path of length $n$ in vertices one may take the minimum with $Cn(1+b)^7e^{3b}$.

**Wilson exteriors on networks.** Fix any $T>0$. There is a constant $C_T$ such that the following statements hold for large $b$. Assume maximum degree at most three. Each route between junctions with only degree-two interior vertices must have **at least $C_T\log(2+b)$ interior vertices**. Include a route returning to its starting junction by another edge. There is no length condition on arms ending in leaves or on components without junctions.

There is an exterior event $\mathcal B$ of probability at most $|S|e^{-Tb}$ under the actual Wilson marginal. Off that event,
$$
 \boxed{\displaystyle
      M_S(\omega)\le C'_T(1+b)^7\log(2+b)\,e^{a b},
      \quad
      \begin{cases}
       a=3 &\text{for paths and sufficiently long cycles},\\
       a=5 &\text{for the full network class}.
      \end{cases}}                                                   \tag{2}
$$
For the first line every cycle must have at least $C_T\log(2+b)$ vertices. No simultaneous supremum over choices of $S$ is intended. One may instead take length threshold $C\log^2(2+b)$, replace the prefactor logarithm by its square and use $|S|\exp(-c b\log(2+b))$ for the exception.

For a reading with $|h|\le w(\omega)$, the unconditional conclusion is
$$
 \|(1-P_S)h\|^2\le C'_T(1+b)^7\log(2+b)\,e^{a b}
          \sum_{i\in S}\|Q_i h\|^2
                    +\mathbb E[w^2{\bf1}_{\mathcal B}].             \tag{3}
$$
This follows by conditioning, using the squared envelope on the exception. In particular one may keep a passive random seed in every conditional averaging operation. The estimate controls fluctuations over $S$ given all the other links. The [remaining joint variance](WILSON_NETWORK_COMPRESSION.md) is essential to the full physical problem.

## 2. From intervals to the graph

We first give a deterministic argument. Except on isolated short cycles treated below, no face contains more than two free links. Indeed three would form a triangle, excluded in any component with a junction by the route condition. For a component with only degree-two vertices a triangle is already the full component. Thus away from short components the conditional law is a spin model on the graph with fixed linear fields and orthogonal pair couplings as in [the path argument](WILSON_CHAIN_BRIDGE.md#3-a-resampling-bound-linear-in-path-length). Different components are conditionally independent.

Fix an integer $L\ge3$. On each maximal stretch of degree-two vertices of size at least $4L$, partition the stretch into groups of sizes $L$ to $2L-1$ by putting the remainder in the last group. Use a deterministic starting point for an entire cycle. Assume all stretches between junctions have size at least $4L$. From the interior of each group, leaving at least one vertex at both ends, select one nonempty interval. The choice may depend on $\omega$ alone. Require that after integrating that interval the interaction $G$ of its two adjacent spins satisfies
$$
     \left|\log\frac{G(a,c)G(a',c')}{G(a,c')G(a',c)}\right|
                               \le\delta,\qquad e^\delta-1\le1/6 .   \tag{4}
$$
This condition is unchanged by rotating the endpoints. Each interval can use its own frame even along a cycle.

Temporarily set aside any entire cycles of size below $4L$. Remove all the selected intervals from the graph. Call a remaining connected piece a core. Each core has at most one junction, has $O(L)$ vertices and meets at most three intervals. It is a path or three arms meeting at one vertex, allowing singletons. This follows by tracing each arm to the first interval or a leaf. A stretch without any interval has fewer than $4L$ degree-two vertices. The graph of cores joined through the intervals has no loops or multiple edges since every subdivided stretch has at least four intervals and an interval-free arm can only lead to a leaf in a component with a junction. Reattaching the intervals incident on just one core still gives a path or a three-arm tree of size $O(L)$.

Integrate the intervals. For any adjacent pair of cores conditional on the others, the density has only one interaction between the pair, so it satisfies (4). Dividing by the product of its two marginals gives a ratio between $e^{-\delta}$ and $e^\delta$, by integrating the two cross-ratio inequalities. The maximal correlation is at most $e^\delta-1$ by centering in the product law and Cauchy–Schwarz. Nonneighbors are conditionally independent.

Here is the projection estimate used twice in this argument. For a positive finite density on a product relative to product probabilities, let $D_i$ be the residual for averaging coordinate $i$ and $H=\sum_iD_i$. If all neighboring pair conditional correlations are at most $\rho$, then
$$
   -2\langle D_i f,D_j f\rangle
       \le\rho(\|D_i f\|^2+\|D_j f\|^2),\qquad
               H^2\ \succeq\ (1-\Delta\rho)H                      \tag{5}
$$
for maximum degree $\Delta$ and conditionally independent nonneighbors. For the first estimate, given the other coordinates and after centering, the two averaging projections have sum at most $1+\rho$ in norm. This follows by bounding the squared norm of addition of the two centered one-coordinate spaces. Hence the sum of the two residuals has nonzero spectrum at least $1-\rho$. Square the sum and expand. For nonneighbors use $\rho=0$. Summing proves the second inequality. The kernel consists of constants by equivalence to product measure, so spectral calculus gives a gap at least $1-\Delta\rho$ when positive. Here the core marginal has gap at least $1/2$.

For any region $U$ of the graph write $v_U(h)$ for the mean conditional variance on $U$ with the rest fixed, throughout at fixed $\omega$. For each core $B$, let $B^+$ include all its incident intervals. Variance decomposition gives
$$
      \operatorname{Var}_\omega h
           \le \sum_{\text{intervals }I}v_I(h)
                          +2\sum_{\text{cores }B}v_{B^+}(h).       \tag{6}
$$
Indeed, given the cores the intervals are independent, so use product variance for the first term. Apply the marginal gap to the average over intervals. With all other cores fixed, the nonincident intervals have a common law independent of $B$ and its incident intervals. Average over them by Jensen. The variance over $B$ of the average over incident intervals is bounded by the joint variance over $B^+$. This proves (6) without any restriction on the dependence of $h$.

The [path bound (5)](WILSON_CHAIN_BRIDGE.md#3-a-resampling-bound-linear-in-path-length) costs at most $CL(1+b)^7e^{3b}$ on each path. For three arms delete the interaction on one edge incident to the junction. This leaves independent paths. Restoring the interaction costs a factor at most $e^{2b}$. In detail, the ratio of the largest and smallest likelihood ratios is at most $e^{2b}$. Compare variance by minimizing squared distance to constants, and compare each one-link energy in reverse by minimizing squared distance to functions of the other links. These two comparisons together cost only that ratio. The same deletion opens an entire short cycle. For three links all on one face delete that face, which also has oscillation at most $2b$ in the log density. The remaining links are independent since no pair shares another face.

Each vertex occurs in at most one interval and at most two enlarged cores. Thus (6) costs at most five times the common local bound. Use product variance across the separate components, including the short cycles. This proves the asserted deterministic bound whenever the required intervals exist.

**Uniform path version.** Use $K$ from [the partition bound (2)](WILSON_CHAIN_BRIDGE.md#2-partition-functions-and-forgetting-the-left-endpoint). Choose $j=\lceil\sqrt K\log(100(2+b))\rceil$, $k=3j+1$, $L=k+2$. Take any interior $k$ consecutive vertices per group. The [endpoint estimate (4)](WILSON_CHAIN_BRIDGE.md#2-partition-functions-and-forgetting-the-left-endpoint) yields (4) here, for all exteriors. Since $L\le C(1+b)^3e^{3b/2}\log(2+b)$ the path cost gives (1), also for any cycle with at least $4L$ vertices. No Wilson probability estimate has entered (1).

## 3. Short intervals with small interaction

We now obtain (4) on much shorter intervals from the Wilson law. Take $k=1+\lceil128\log(2+b)\rceil$ consecutive degree-two vertices inside a group, in a frame making the internal interactions ordinary dot products. Call the interval good if for **some** assignment $s_i$ of unit spins the following hold.

* At every vertex, each of the four unit vectors from single-free-link faces is within chord distance $1/100$ of $s_i$.
* On every internal edge, $|s_i-s_{i+1}|\le1/100$.

This test depends only on the exterior of $S$. Equivalently it minimizes the maximum of finitely many continuous chord lengths over a compact set. The two faces leading out of the interval play no role. For the estimates within the interval let the two external endpoint spins vary arbitrarily in the **closed unit ball**.

Given any other interval spins, an adjacent pair has score $A\cdot u+B\cdot v+u\cdot v$. For $e$ the first assigned unit spin of this pair,
$$
 |A-4e|\le1.04,\qquad |B-4e|\le1.08,\qquad |A|,|B|\le5 .
$$
The 1 allows a completely arbitrary neighbor beyond the pair. In particular both lengths are at least $2.92$ and $A\cdot B>5$ since $16-4(1.04+1.08)-1.04\cdot1.08>5$.

We claim a uniform pair maximal correlation at most $2/5$ for sufficiently large $b$. At a maximizing pair $u_*,v_*$,
$$
         A+v_*=\lambda u_*,\quad B+u_*=\tau v_*,
                               \qquad 3<\lambda,\tau\le6.
$$
Indeed $A\cdot(B+u_*)>0$ and $B\cdot(A+v_*)>0$, giving the lower bound by $2.92^2+1>9$. The quadratic loss formula of [the cap argument](WILSON_CHAIN_BRIDGE.md#2-partition-functions-and-forgetting-the-left-endpoint) also proves uniqueness.

For clarity, the [pair operator argument](WILSON_TILTED_PAIR_LIMIT.md#2-convergence-of-the-conditional-expectation-operator) extends to these parameters as follows. Pass to a subsequence with convergent maximizers, tangent frames and field lengths. Set $x=\sqrt b(u-u_*)$, $y=\sqrt b(v-v_*)$. Use independent reference laws $\pi,\nu$ proportional to the rescaled Haar laws times $e^{-\lambda |x|^2/2}$ and $e^{-\tau |y|^2/2}$, respectively. The exact remaining density factor is $e^{x\cdot y}$ up to normalization. On identifying the marginal $L^2$ spaces with the reference spaces by the square roots of densities, the conditional expectation kernel is
$$
   K(x,y)=\frac{e^{x\cdot y}}
   {\sqrt{\int e^{x\cdot z}\,d\nu(z)\ \int e^{z\cdot y}\,d\pi(z)}} .
$$
For each variable use a common uniform angle in $S^2$ and a common uniform radius quantile. For $x$ the radial density at $l$ is proportional to $l^2(1-l^2/(4b))_+^{1/2}e^{-\lambda l^2/2}$. The radial component along $u_*$ is $-l^2/(2\sqrt b)$, the tangent length $l\sqrt{1-l^2/(4b)}$. Thus these fixed realizations converge almost surely to the independent tangent Gaussians. The denominator integrals converge by the uniform radial tails and are bounded below by $e^{-C|x|},e^{-C|y|}$ respectively by Jensen. The kernels are uniformly bounded in $L^{5/2}$ since $x\cdot y\le(|x|^2+|y|^2)/2$ and both field lengths exceed 3. This proves convergence in Hilbert–Schmidt norm on the fixed spaces.

The tangent Gaussian joint precision has diagonal blocks $\lambda I,\tau I$ at the limiting values and off-diagonal block the negative matrix of inner products of the two tangent frames. Its singular values in absolute coupling are at most one. Diagonalize this coupling by independent orthogonal transformations. Each Gaussian pair then has correlation of absolute value at most $1/\sqrt{\lambda\tau}\le1/3$. Conditional expectation on tensor products of normalized Hermites multiplies by the corresponding products of correlation powers, from the Gaussian exponential generating function. Hence the second singular value is at most $1/3$. The first singular value is one from constants, both before the limit and after, and is simple by positivity. Norm convergence gives the claimed $2/5$ uniformly by contradiction along subsequences. This argument includes readings supported in tails.

Equation (5) with degree two yields a conditional gap at least $1/5$ on the entire good interval. Apply the [heat propagation bound (4)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) at time $k-1$ with graph distance and $\theta=1/10$. Since $A_\theta\le2(e^\theta-1)^2$ and $e^{1/10}\le10/9$, the covariance of two centered unit-norm endpoint functions is at most $5e^{-(k-1)/16}$ in absolute value. The spectral term there vanishes by the interval gap.

Interpolate both external endpoint spins along straight chords between the two choices. The mixed derivative of the log interval integral is $b^2$ times the covariance of the first and last spins dotted with the respective chord velocities in their frames. The standard deviations are at most two apiece. Integrating both parameters yields
$$
        \left|\log\frac{G(a,c)G(a',c')}{G(a,c')G(a',c)}\right|
                 \le20 b^2 e^{-(k-1)/16}=o(1).                      \tag{7}
$$
This gives (4) uniformly for sufficiently large $b$.

## 4. Counting failures without independence

In each group take $m$ deterministic candidates of length $k$ with a separating vertex, leaving at least one vertex at either end. Use $L=m(k+1)+2$. Select the first good candidate. If there is none, even the actual current Wilson configuration must have, for each candidate, a marked face of price $1-\operatorname{Re}U_p\ge1/20000$. This is half the square of the chord threshold. Mark all the four single-link faces per vertex and all the internal edge faces for each candidate. These sets are disjoint, of total size below $5mk$ in the group. The [simultaneous face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with coefficients $1/4$ and Markov's inequality give
$$
   \Pr(\text{no good interval in the group})
      \le \exp\!\left(-bm/80000+(15\log2/4)mk\right)
      \le e^{-bm/160000}                                             \tag{8}
$$
eventually. The argument integrates over the original field. The event itself depends only on the exterior of $S$, so its probability under that marginal is identical. There are at most $|S|$ groups. Taking $m=\max(1,\lceil160000T\rceil)$ proves (2) with $C_T$ chosen to dominate $4L/\log(2+b)$ for large $b$. Taking $m=k$ gives the squared logarithm version. This finishes the proof of (3).

## 5. A connected example in four dimensions

Here is one way to realize graphs with many loops in all four directions, using ordinary plaquettes. Use coordinates $(x,y,z,t)$ and an open box with enough padding in the torus. Space grid centers by $8H$ ticks on each axis. At a center put a square perimeter of half-side $2H$ in the $xy$ plane. A vertex of this perimeter represents a positive $t$ link starting there. Use all lattice sites on the perimeter. Add the following connections to available positive grid neighbors.

* In the $x,y$ directions connect facing side midpoints by a straight run of $t$ links, including the two endpoints.
* In the $z$ direction use the point of offset $((-1)^{j_z}H,2H,0,0)$ and its counterpart at the next center. Here $j_z$ is the grid index of the lower center. Join by $t$ links along the $z$ segment.
* In the $t$ direction take offset $((-1)^{j_t}H,-2H,0,0)$. From the corresponding lower point $p$ use positive **$z$ links** at $p+i e_t$, $1\le i\le8H$. The two $t$ links at $p,p+8H e_t$ are already present.

For $H\ge3$, different attachment sites on a perimeter are at least $H$ steps apart along the perimeter. Parallel links can only be cofacial when one is a transverse unit translate of the other. Thus the runs of $t$ links give exactly their intended edges, and the $z$ runs give consecutive edges within each run. A $z$ link at $q$ can meet $t$ links starting only at $q,q-e_t,q+e_z,q+e_z-e_t$. On its run the first two possibilities meet the upper and lower ends. The last two cannot occur since $z$ connections use the opposite side of the square. Alternation of the offsets separates incoming and outgoing attachments. This verifies the induced graph, including at turns. Every junction has degree three and routes between them have at least $H-1$ interior vertices. Contracting the perimeters and connecting runs gives the original four-dimensional grid as a minor.

Take $H-1\ge C_T\log(2+b)$. The grid can then span a fixed physical box with its number of cells diverging on each axis for $\log d\asymp b$. The free links occupy only order $H^{-3}$ of the links in a large such box. Connectivity and four-dimensional extent alone do not allow one to release the intervening links.

A different example gives positive density using paths only. On each time layer take a nearest-neighbor serpentine traversal of a three-dimensional grid of side $m$, scale the vertices by two and include each taken edge midpoint. Use positive $t$ links at exactly these sites. Distinct even vertices and distinct midpoints have mutual lattice distance at least two within each type. Each midpoint touches exactly the two endpoints. Thus there is an induced path of $2m^3-1$ links per layer and separate layers are noninteracting. This occupies asymptotically one quarter of that direction in a transverse box of side $2m$.

## 6. Checks and limits

The [finite replay](scripts/wilson_chain_bridge_checks.py) enumerates incident plaquettes for three open samples of the four-dimensional construction and compares with the intended graph. The largest has 51,648 free links, 1,536 junctions and cycle rank 769. These small samples check the geometry. They are not simulations of the asymptotic separation threshold. The [record](data/wilson_chain_bridge_checks.json) also checks the crossing construction, kernel contractions and the [response reduction](WILSON_NETWORK_COMPRESSION.md). The [Lean file](UnifiedTheory/Audit/WilsonChainBridgeBounds.lean) and [axiom checks](scripts/CheckWilsonChainBridgeBounds.lean) cover 22 finite deductions. The analytic probability estimates and continuum claims are outside those checks.
