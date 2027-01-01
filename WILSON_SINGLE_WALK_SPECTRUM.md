# One fixed closed walk at a time

30 December 2026 (New York) · Conditional reconstruction proof for review · [The overlap argument](WILSON_DELAY_VOLUMES.md) · [Sampling and projection](WILSON_LOCAL_PROJECTION.md) · [Geometry and backgrounds](LOCAL_QUANTUM_GEOMETRY.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The remaining Wilson test

Fix a nonempty bounded open rectangular box $B$ with closure in positive Euclidean time. Use the original periodic $SU(2)$ four-cubes, the mesh limit before the period limit, and the hypotheses detailed below. At each sufficiently large but **fixed** retained level $h$ take all individual closed walks $\gamma$ of the $h$ grid in a smaller box $B_0\Subset B$. Include repeated edges, reversed edges, self-intersections and the trivial walk. Keep the placements and the walk fixed as the finer grid $N$ and the physical period $P$ increase. Let $U_h$ be the field obtained by the actual forward sampling of the original fine field $U_N$. Define the real bounded reading
$$
 F_{h,\gamma}(U_N)=\mathbb E[\tau(U_h(\gamma))\mid U_N],
 \qquad \tau(H)=\tfrac12\operatorname{Tr}H .
$$
Use $h$ large enough that its entire input cone is in $B$. With a **single common ordered limiting procedure** for all the walks and integer delays, write
$$
       p_j(h,\gamma)=\lim_{\mathcal U}\mathbb E[
          (\Theta F_{h,\gamma})\,\tau_j F_{h,\gamma}],\qquad
       b_n(h,\gamma)=p_n-2p_{n+1}+p_{n+2}.                         \tag{1}
$$
Here $\tau_j$ translates time by $j$ physical units. In an implementation use independent sampling randomness conditional on the fine field in the two copies, with the entire reading rule reflected in the first. This also describes the experiment when reflection of a single blocked field has not been established. Only the ordinary fine law needs reflection positivity.

A sufficient test for selected mass at least $m>0$ is
$$
 \boxed{\displaystyle
       \text{for every fixed }h,\gamma,\qquad
          \limsup_{n\to\infty} b_n(h,\gamma)^{1/n}\le e^{-m}.}       \tag{2}
$$
It suffices to use any unbounded sequence of admissible retained levels on the same calendar. The large delays can be restricted to a separate unbounded subsequence for each walk. Even a bound $C_{h,\gamma,\epsilon}e^{-(m-\epsilon)n}$ for each $\epsilon>0$, with an arbitrary finite constant and starting delay depending on the fixed walk, would suffice. Uniformity of the **rate** is essential. No projection onto a single symmetry sector is made. The test uses a countable collection of walks, with no common length bound.

We have not proved (2). The conclusion below identifies the data one could use for a proof. In particular it does not transfer a spectral estimate for a single background connection to the interacting gauge law.

With the explicit final noise law, a [finite list of walks at each retained grid](WILSON_FINITE_WALK_WINDOW.md) suffices. That argument supplies a length bound and an alternative test requiring vanishing at a single positive energy.

## 2. Why single walks carry joint information

On a finite connected graph with $SU(2)$ links and vertex gauges, the real linear span of $\tau(U(\gamma))$ for single closed walks is uniformly dense in the real continuous invariant functions. This is the familiar loop-algebra mechanism behind [the lattice Mandelstam identities](https://arxiv.org/pdf/hep-lat/0702007#page=4) and [Loll's loop variables](https://dspace.library.uu.nl/bitstream/1874/7500/1/loll_92_independent_su2_loop_variables.pdf). Here is a short proof including the quantifiers we need.

For two loops at one base point, Cayley–Hamilton gives $H+H^{-1}=2\tau(H)I$ and hence
$$
          \tau(G)\tau(H)=\tfrac12[\tau(GH)+\tau(GH^{-1})].           \tag{3}
$$
Transport a loop at another vertex to this base point along a connector and its reverse. Its trace stays unchanged, and both terms on the right are single walks. This proves closure under products. The empty walk supplies constants.

For separation of orbits, fix a spanning tree and use vertex gauges to make every tree link the identity. The remaining links are based holonomies, defined up to one simultaneous conjugation. Half-traces of singles, pairs and triples fix precisely their simultaneous conjugacy class by the [quaternion argument](LOCAL_QUANTUM_GEOMETRY.md#5-recovering-the-gauge-connection-from-closed-walks). Thus the algebra separates points of the compact Hausdorff quotient. Real Stone–Weierstrass proves density. In particular **the expectations of all single walks determine the entire probability law on gauge orbits**. They also determine an invariant probability law on the original graph, by averaging any continuous test over gauges.

The graph proof also applies to all finite sets of based loops in a smooth random connection. Conjugate loops at other sites by paths to the base point. Equation (3) reduces expectations of all products to single-walk expectations. The bounded traces have a determinate joint distribution by polynomial density on a cube. A pointwise reconstruction from mean holonomies alone would in general be invalid. This argument instead identifies a distribution from the full indexed family, including concatenations.

## 3. The projected space generated by the walks

Use the [unselected OS space and projection](WILSON_LOCAL_PROJECTION.md#1-summary) on strict primary words, with the rotation and interior analyticity inputs of [the quadrant argument](WILSON_QUADRANT_CORE.md#2-why-open-sets-of-placements-are-total). Assume the [M20 sampling and approximation bounds](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md#1-approximation-statement) and the reflected grid and projection estimates on that same family. In particular, for any fixed strict word $A$ placed in a still smaller $B_1\Subset B_0$, the [projected primary approximation (6)–(8)](WILSON_LOCAL_PROJECTION.md#5-convergence-of-the-primary-approximations-on-a-fixed-box) gives bounded readings
$$
 V_h=\mathbb E[f_{N,P,h}(U_h|_{\Gamma_h})\mid U_N],\qquad
     \|\mathcal P V_h-A\|\longrightarrow0 .                         \tag{4}
$$
Here $\Gamma_h$ is a finite connected graph in $B_0$ containing the needed links. At each fixed $h$, its size and the bound on $\|f_{N,P,h}\|_\infty$ are independent of $N,P$, possibly enormous in $h$. We allow the prescription to vary with $N,P$. Assume the fixed-calendar grid, shrinking read cones, [gauge covariance](WILSON_BLOCKED_LOOP_READINGS.md#3-which-symmetries-can-be-erased-on-a-strip) and [last independent smooth noise](WILSON_BLOCKED_LOOP_READINGS.md#4-rounding-on-a-marginal-with-a-long-range-action) of the actual sampling at each fixed level. The last noise is used below to prevent dependence of the approximating walk list on the finer cutoff.

For any one common ordered ultralimit in this construction,
$$
 \boxed{\displaystyle
 \overline{\operatorname{span}}_{\mathbb C}
       \{\mathcal P F_{h,\gamma}:h,\gamma\text{ as above}\}
                                      =\mathcal H_{\rm strict}.}    \tag{5}
$$

**Gauge average.** We may average $f_{N,P,h}$ over all vertex gauges of $\Gamma_h$ without changing its projection. A coarse gauge lifts to a fine gauge by assigning the required values at the embedded vertices and extending by the identity elsewhere. Covariance of the forward channel then implements the change of the coarse output inside the conditional expectation. The fine law is invariant and the reflected test against a strict smeared word is unchanged, by disjoint supports or by gauge invariance. Equivalently move the lifted gauge across the fine integral before averaging. The mixed pairings define $\mathcal P$. The distinction between gauge covariance of a kernel and pathwise covariance for a fixed random seed is important here.

**Removing finer-cutoff dependence.** At a fixed $h$ let $\sigma$ be product probability Haar on the finite graph. The conditional densities of $U_h|_{\Gamma_h}$ given $U_N$ lie in a common relatively compact set in $L^1(\sigma)$. Indeed, condition further on the finer input and all tags of the last noise. The density is then a product of group noise densities with bounded concentration at this fixed level, hence uniformly bounded and equicontinuous in the output coordinates, independently of the predicted centers. Both bounds survive mixing. The output space is compact so Arzelà–Ascoli applies.

Take the weak-star ultralimit of the gauge-averaged $f_{N,P,h}$ in the bounded ball of $L^\infty(\sigma)$. It is one invariant $f_h$ up to null sets. Convergence against the conditional densities is uniform over this compact family, by a finite $L^1$ net and the common sup bound. Thus replacement by $f_h$ costs zero in limiting fine sup norm and hence in projection norm. This step does not interchange weak-star convergence with an arbitrary changing law.

Approximate $f_h$ to arbitrary accuracy in $L^1(\sigma)$ by a continuous function, then average that function over the vertex gauges. The conditional densities have a common upper bound, so the error in conditional expectation is uniformly small. By §2 the continuous average can be approximated uniformly by a finite complex linear combination of the single walks on this graph. Conditional expectation and projection preserve the resulting approximation, since the reflected norm is bounded by the sup norm. For every fixed $h$ the vector $\mathcal P V_h$ is consequently in the closed span in (5). First perform this argument at fixed $h$. Only then use (4) and the totality of point words in $B_1$. This proves (5).

## 4. From each separate walk to a common spectral exclusion

For $F=F_{h,\gamma}$ the reflected moments have a positive limiting measure $\eta_F$ on $[0,1]$ in $x=e^{-E}$. At finite cutoff the energy differences can have either sign. Bounds on every fixed integer moment in the ordered limit give support in $[0,1]$ as in [the thermal projection argument](WILSON_THRESHOLD_DENSITY.md#2-the-spectral-measure-in-the-projected-subspace). That proof gives
$$
 \eta_F\ge \mu_{\mathcal P F},\qquad
 b_n(h,\gamma)=\int x^n(1-x)^2\,d\eta_F(x)\ge0 .                    \tag{6}
$$
Here $\mu$ is the spectral measure of the unselected $e^{-H}$. For clarity, the first inequality follows by projecting arbitrary finite sums of positive time translates of $F$. The squared norms give the inequality on squares of polynomials. Uniform approximation of square roots of continuous nonnegative functions then gives the measure order.

The $n$th root of the integral in (6) converges to the supremum of the support of $(1-x)^2d\eta_F$, with zero for the zero measure. The upper bound is immediate, and every smaller nonnegative number has positive weight above it. This proves the subsequence assertion in §1. Equation (2) therefore excludes $(e^{-m},1)$ in $\mu_{\mathcal PF}$ for each walk. The same **bounded spectral projection** vanishes on the dense span (5), hence on the full strict space. This last step involves no sum of the walk-dependent decay constants. Apply [the selection and relativistic continuation argument](WILSON_SELECTED_HOLE.md#1-the-claim-and-the-precise-input) under its stated phase, boundary, spectrum and cyclicity hypotheses. This proves the claimed conditional selected gap.

There is also a direct normalized version. Let $u_j=1+p_j$, $G_{01}=u_{n+1}/\sqrt{u_nu_{n+2}}$, with diagonal entries one. The added one is a stationary component. Then
$$
           b_n \le u_n u_{n+2}-u_{n+1}^2 \le 2 b_n .               \tag{7}
$$
For the first bound expand and use Cauchy–Schwarz on $\eta_F$. For the second use $u_n b_n-(u_n-u_{n+1})^2$ for the middle expression, with $u_n\le2$. Since $1\le u_j\le2$, the decay test is unchanged using $1-G_{01}^2$ in place of $b_n$.

More generally, use the [variable-size overlap matrices](WILSON_DELAY_VOLUMES.md#2-a-test-on-ordinary-four-cubes-with-missing-delays) with $p_j(h,\gamma)$ in place of the probabilities. Under the additional rotation-domain conclusion of [the local projection](WILSON_LOCAL_PROJECTION.md#1-summary) and [its density consequence](WILSON_QUADRANT_CORE.md#4-the-energy-inequality-on-a-larger-domain), the projected measures have continuous densities at positive energies. Any nonzero spectral weight strictly below $m$ and above zero gives a positive lower density on some compact interval in that band. Equations (4)–(5) of the matrix argument then contradict exponential decay at rate $m$ for that walk. The use of a continuous density is unnecessary for (2) or (7).

## 5. Exact scope at finite cutoff

Even prior to taking any limit, for the [event test](WILSON_DELAY_VOLUMES.md#2-a-test-on-ordinary-four-cubes-with-missing-delays) on a connected fine box the supremum over events equals the supremum over **$[0,1]$-valued finite real linear combinations of single closed-walk traces**, for a fixed finite window with disjoint reflected boxes. Take a box with at least one link. Replace the indicator by its average over all vertex gauges in the box. The two gauge averages in every pairing can be made independently since the copies have disjoint vertices. The averaging leaves the reflected pairings unchanged. Approximate the resulting invariant function in marginal $L^2$ by continuous invariant functions valued in $[0,1]$, using clipping and gauge averaging. Approximate uniformly by §2 and shift and rescale back to $[0,1]$ with negligible cost. All finitely many pairings converge, as do the eigenvalue and determinant tests and minima over finitely many schedules.

Conversely every such bounded invariant function $f$ can be realized as the gauge average of an indicator. Choose a link in the box and apply the continuous Haar distribution function of its real quaternion part to get $U$. Use the event $U\le f$. Under integration over one endpoint gauge the link becomes Haar and $f$ stays fixed, even when $f$ reads that link. This proves the equality. Products from opposite boxes can themselves be expanded by (3) using a connecting path on the whole lattice.

This finite-cutoff equivalence allows coefficients and lengths to vary arbitrarily. The passage to **fixed** walks in (2) instead uses the actual sampled grids, the noise compactness argument and the common projection. It neither bounds the required loop complexity in advance nor permits a separate extraction for each requested pairing.
