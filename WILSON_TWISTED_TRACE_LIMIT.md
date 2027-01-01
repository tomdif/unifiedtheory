# Center twists along the Wilson refinement and electric projections

26 December 2026 · Conditional proof for review · [Balanced limit](WILSON_PERIODIC_MEASURE_LIMIT.md) · [Periodic quotients](WILSON_SHIFTED_TRACE_LIMIT.md#2-a-fixed-sheared-torus-in-the-balanced-argument) · [Seam conventions](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md) · [Wave 75 observations](mass_gap_swarm_20261221/route_f_formal_comp/WAVE75_LAMBDA00_TWIST_VORTEX_AND_ISO4D_CASCADE.md)

## 1. Statement

Let $\omega$ be an alternating matrix over $\mathbb F_2$ in four directions. All six bits are independent. With probability Haar, put a price $B(1-\sigma_p\operatorname{Re}U_p)$ on each face, using a closed sign background with products $(-1)^{\omega_{ij}}$ on the coordinate two-tori. Denote the resulting partition function by $Z_\omega$. Use the bare prescription $q(B_n+h_0)-n\to u$, $d=2^n$ as in the first link. Assume the analytic estimates used in that limit. We obtain on all real rectangular lengths $x_\mu>0$, including arbitrary rounding $N/d\to x$,
$$
 \boxed{\displaystyle
 e^{-(\prod N_\mu) f^\infty_{B_n}}Z_\omega(N,B_n)
        \longrightarrow {\cal Z}_{\omega,u}(x),\qquad
       0<{\cal Z}_{\omega,u}(x)\le {\cal Z}_{0,u}(x)<\infty.}        \tag{1}
$$
Use the ordinary **untwisted** bulk pressure for every $\omega$. The limits are jointly continuous with $u$ and real analytic in the four lengths. They are covariant under coordinate permutations acting also on $\omega$. Thus the twist free energy $-\log({\cal Z}_{\omega,u}/{\cal Z}_{0,u})$ is finite at each fixed shape, including for a rank-four background. Its large-volume behavior does not follow from (1).

Choose one direction as time, write $a$ for its three bits and $m$ for the remaining spatial bits, and set $X$ equal to the three spatial lengths. Let $e\in\mathbb F_2^3$ denote electric flux. Then
$$
 {\cal Z}^{\,e}_{m,u}(X,t)=
     \tfrac18\sum_{a\in\mathbb F_2^3}(-1)^{a\cdot e}
                                {\cal Z}_{(m,a),u}(X,t)
      =\sum_j r_{m,e,j}(u,X)^t,\qquad r_{m,e,j}\ge0 .                \tag{2}
$$
The entries, in decreasing order and with multiplicities, are the limits of the corresponding projected bare transfer entries raised to $d$ and multiplied by the common per-$d$-ticks bulk factor. The list may at this point be empty, filled by zeros, except in the neutral sector $e=0$. The largest entry of the full spatially twisted list occurs in that neutral sector. It need not be strictly larger than the other entries by this argument.

The new point is to follow the **same nonzero flux** at every resolution of the positive integration. Merely pulling a fine two-cocycle back by doubling the coordinates in a fixed torus would give the wrong answer over $\mathbb F_2$.

## 2. A lift giving one flux at every scale

More generally take basis columns $P_i$ of the integer period group of a fixed quotient of the cover $\mathbb Z^4$. Let $v(x)=P^{-1}x$ in this section only. Use bits $\omega_{ij}$ with $i<j$ and define on the cover the vertex signs
$$
    s_i(x)=(-1)^{\sum_{j>i}\omega_{ij}\lfloor v_j(x)\rfloor}.
$$
Take independent Haar links on one set of representatives. Extend from there by
$$
  U(x+P_i,y+P_i)=s_i(x)U(x,y)s_i(y)^{-1} .                            \tag{3}
$$
The discrepancy between the two orders of shifting a vertex by $P_i,P_j$ is the constant central sign $(-1)^{\omega_{ij}}$. These discrepancies cancel between the endpoints of an edge, so the extension is well defined. Evaluate the ordinary Wilson plaquettes on this lift with one base per quotient site. On a rectangle with representatives $0\le x_i<N_i$ the $ij$ face has an additional sign precisely at the two simultaneous seams when the bit is set. Changing representatives is a link-sign change. This is the standard background in (1), also fixed by its six products since closed sign assignments modulo link-sign changes represent $H^2(\mathbb T^4;\mathbb F_2)$.

At a step use $2P$ for the input and $P$ for the output. For every $i,x$ one has
$$
                       s_i^{\,2P}(2x)=s_i^P(x).
$$
Every path in the observation from $2x$ to $2y$ therefore transforms by the two required endpoint signs on a period translation. The radial precision and its Haar normalization are unchanged; the mean transforms by those endpoint signs even at a zero mean. Cell trees are fixed on one set of representatives and their gauge changes are extended periodically. The free vector displacements relative to the covariant centers are ordinary periodic vectors. The output Haar variables are independent on representatives before tilting. This implements a normalized step **from** the background on $2P$ **to** the background on $P$.

For detail on the other parts of the change of variables:

* One may equivalently view (3) as an ordinary configuration on periods $2P_i$, satisfying additional equivariance. All local gauge-invariant prices and tests repeat after $P_i$. The deterministic local estimates and the global inequalities in the marked step apply to this lift; for an extensive deterministic inequality sum over the doubled cover and divide by 16. More generally the word bounds apply on the whole cover. Local repair, truncation and the assignment of prices are by paths, clamped gauge-invariant evaluations or geometric choices. Clamping a vertex sign field along the same vertex map as the links gives the gauge transformation on a clamped completion, including on collapsed edges. Thus these operations descend. Free-link tree representatives transform like the lifted links after the tree gauge is restored. On the larger torus any choice using parity of a fine base agrees on translated copies because every input period is even at an actual doubling step.
* **Do not** restrict a probability estimate to a measure-zero equivariance set on a larger torus. Use product Haar on the representatives and only one set of independent compact fluctuation vectors. The mixed derivative rows in those variables are bounded by the summed cover rows, by the triangle inequality over images. A pivot lower bound is inherited by testing the repeated vector on the larger torus and dividing both quadratic forms by 16. The same argument applies with the fixed excluded neighborhoods repeated, and the compact barrier is on the actual independent coordinates. The weighted covariance, moment, interpolation and marginal comparisons thus work on the quotient itself. Each embedded patch has an ordinary lift; the comparison to a clamped cover evaluation at smaller radius uses that lift. No cover expectation is evaluated conditioned on equality among its distinct copies.
* Signed transfers of constants cancel on summation since the scalars are periodic. The formal coefficients, the regular remainder recurrence and the low-grade sources are defined on the common cover, and use the same subtraction at identity there, even if identity is not a physical twisted configuration. The nonembedded contributions are retained or costed by the same size bounds as in [the fixed-quotient argument](WILSON_SHIFTED_TRACE_LIMIT.md#2-a-fixed-sheared-torus-in-the-balanced-argument). In particular a large wrapping mark set uses its actual signed physical data. Embedded free patches compute the identical local functions in a local trivialization. The threshold and Haar null-set proof is unchanged by fixed endpoint signs. All finite-grade stabilized lists are still on a finite product of link spaces at each fixed remaining depth. One can include the finitely many additional background choices at each period matrix in the threshold avoidance.

These checks give the integrated representation with the same scalar and error as in [the radial iteration](WILSON_RADIAL_EXTENSION.md). We still need a positive lower bound for the retained finite integral at fixed remaining depth. A flat twisted field cannot be used for all choices of the signs.

## 3. A small-curvature field even without a flat connection

Use $J$ a fixed imaginary unit quaternion. In an auxiliary abelian frame put, on each directed cover edge $x\to y$,
$$
 \widetilde U(x,y)=\exp\left[J\pi\sum_{i<j}\omega_{ij}
             \int_{[x,y]}v_i\,dv_j\right],\qquad
 g_i(x)=\exp\left[-J\pi\sum_{j>i}\omega_{ij}v_j(x)\right] .
$$
The integral is on the straight edge in the linear coordinates. Under the period $P_i$ these links transform as in (3) but with $g_i$ in place of $s_i$, since $v_i$ increases by one. The two transition systems have the same central discrepancy. Consequently there is a well-defined vertex function $h$ on the cover, arbitrary on representatives and extended by
$$
                h(x+P_i)=s_i(x) h(x)g_i(x)^{-1}.
$$
The transformed links $h(x)\widetilde U(x,y)h(y)^{-1}$ satisfy (3). By integration around a unit face their chord from identity is at most $C\|P^{-1}\|^2$. When $P=2^k P_0$ this is $O_{P_0}(4^{-k})$. On a rectangular $ij$ face it is at most $\pi/(N_i N_j)$.

For fixed sufficiently large $k$, a neighborhood of these links contains a product of Haar caps of positive measure on the representatives on which all empty-configuration witness tests pass. Indeed the finite list of truncated virtual refinements in the tests has a uniform small-chord neighborhood working for every level, by the regular estimates. The bounded densities and regular prices on this fixed quotient then give a positive lower bound, independent of the starting depth once the stopping parameter is in its fixed window. This replaces the identity caps of [the balanced proof §5](WILSON_PERIODIC_MEASURE_LIMIT.md#5-removal-of-the-last-cutoff). The bound is allowed to depend on $k$.

We therefore obtain the same Cauchy estimate for any finite balanced linear combination of the bare logs, with possibly different background matrices in the terms. It gives (1) at dyadic lengths by subtraction against an ordinary unit cube, using the ordinary bulk limit. In the same way (3) of [the shifted trace argument](WILSON_SHIFTED_TRACE_LIMIT.md#2-a-fixed-sheared-torus-in-the-balanced-argument) extends to a fixed dyadic period matrix with a fixed background in its chosen basis.

## 4. Real lengths and positivity

In a chosen axial time reading take the static magnetic signs on every spatial slice. The other three bits insert the seam flip $U_a$ at the closing. With $T_m$ the static transfer,
$$
         Z_{m,a}=\operatorname{Tr}(T_m^s U_a),\qquad
             P_e=\tfrac18\sum_a(-1)^{a\cdot e}U_a .
$$
The flips commute on the physical slice and commute with $T_m$. The latter has nonnegative spectrum and a positive integral kernel: the temporal factor is the positive one-link kernel followed by gauge projection, and the signs enter the spatial multiplier on each side. These are the [ordinary seam identities (N1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#1-sign-conventions-and-two-traces). Moving a seam is a change of gauge for the flip on physical states. Thus $0<Z_{m,a}\le Z_{m,0}$, and removing the bits involving one direction at a time gives $Z_\omega\le Z_0$ on the same rectangle.

This upper bound supplies earlier-clock bounds in **every** axial reading, hence uniform local Lipschitz estimates of the bulk-subtracted traces on the grids as in [the rational reading §2](WILSON_SHEARED_PERIODS.md#2-limits-at-rational-translations). Together with dyadic convergence they prove convergence on arbitrary rounding sequences and continuity with $u$. For strict positivity fix a target box. Begin with a dyadic box strictly smaller in all lengths. Increase one length at a time from its starting value $t$ to $t'>t$, keeping the others fixed. For any $0<r<t$, [the return inequality (A3)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#2-closing-with-a-shift) gives
$$
     {\cal Z}_{m,a}(t)
        \le {\cal Z}_{m,a}(t')^{(t-r)/(t'-r)}
                {\cal Z}_{m,0}(r)^{(t'-t)/(t'-r)}.
$$
Use even rounded ticks on this axis, the same spatial periods, and the multiplicative inequality before passing to the limit. The affine bulk term cancels. The last factor is bounded, so positivity persists. The assignment of $m,a$ changes with the time direction, always representing the same four-dimensional $\omega$.

At each magnetic $m$ the projection formula gives the left side of (2) as a limit of positive power sums. Each has trace bounded above by the ordinary unprojected one. The earlier-clock tail, compactness and successive largest-root argument of [the rectangular spectrum §3](WILSON_PERIODIC_TRACE_LIMIT.md#3-the-transfer-list-and-its-tails) prove (2), including continuity of every ordered entry in the nonnegative topology. Kernel positivity and flip symmetry give a neutral largest eigenvalue on the lattice, hence in the limit. Positivity of $\mathcal Z_{m,0}$ prevents the largest entry vanishing. Summing the eight traces with their characters gives the complex continuation of each twisted reading in its clock, bounded by the untwisted function at the real part. The same holds on each axis, so the [Chebyshev argument](WILSON_PERIODIC_TRACE_LIMIT.md#4-analyticity-in-all-four-real-lengths) gives the claimed joint real analyticity. The logarithm is therefore also real analytic at every positive shape.

## 5. Consequence for the neutral test

For $m=0$ let
$$
 L_u(s)=\tfrac18\sum_a {\cal Z}_{(0,a),u}(2s,2s,2s,s),\qquad
 M_u(s)=\tfrac18\sum_a {\cal Z}_{(0,a),u}(2s,2s,2s,2s).
$$
The limiting neutral deficit $1-M_u(s)/L_u(s)^2$ is in $[0,1)$ and is analytic in $s>0$. The ratio has no common bulk term. If for some $s$ it is strictly less than the threshold in [the neutral comparison, part 1](WILSON_NEUTRAL_PURITY.md#1-the-result-and-the-symmetry-issue), that comparison applies on the original fine lattices at clocks approaching $s$ in units of $d$. It yields a neutral gap in those units bounded below on all sufficiently large cubes. The comparison needs a small **neutral purity deficit**. Knowledge of one magnetic twist free energy alone gives neither $L_u$ nor its relation to $M_u$, even though an axis exchange can turn that twist into an electric closing on a permuted box.

The largest magnetic entries are at most the ordinary largest entry by the unprojected bound and long clocks. At each fixed shape the sum of the neutral weights is at least $1/8$ of its magnetic trace, by strict positivity in (1). The other projected sums in (2) involve cancellation. Neither estimate by itself proves a neutral spectral gap as the box grows.

