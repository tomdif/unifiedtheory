# How close the Wilson loop test gets to the required decay

30 December 2026 (New York) · Conditional analytic proof for review · [Original finite lists](WILSON_FINITE_WALK_WINDOW.md) · [Density bound](WILSON_AXIAL_MELLIN.md) · [Exact diagonals](WILSON_ALIGNED_PRIMARY.md) · [Checks](scripts/wilson_loop_density.py) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. A bound on the Wilson law and the unresolved coefficient

The [earlier criterion](WILSON_FINITE_WALK_WINDOW.md#1-the-test) needs a zero lower limit after multiplying the loop statistic $T_n$ by $\sqrt n$. Here is the corresponding upper estimate. On the **original periodic Wilson cubes** use the [pressure, component momentum cone and ordinary transfer hypotheses](WILSON_AXIAL_MELLIN.md#1-result-and-inputs). Use the same mesh and period limits as the earlier criterion. For a fixed target $M>0$, $u=e^{-M}$ and even $n$,
$$
  \boxed{\displaystyle
      0\le\limsup_P\limsup_N T_n(M)
                    \le C_{B,M}\,n^{-1/2}.}                         \tag{1}
$$
The proof also applies to the supremum over all individual bounded readings before the limits, with the same bound for the filter applied to one reading of sup norm at most one. There is no need to bound the number of loops in a list. No construction or selection of a continuum vacuum enters (1).

More precisely, in any common ordered limiting choice $\mathcal U$,
$$
 \begin{aligned}
   \sqrt n\lim_{\mathcal U}T_n(M)
       &=\frac{\sqrt\pi}{u}\,\mathcal D_{\mathcal U}(M)
                           +O_{B,M}(n^{-1/4}),\\
   \mathcal D_{\mathcal U}(M)
       &=\sum_{h\ge h_0}\frac{2^{-h}}{|\mathcal C_h|}
                   \sum_{\gamma\in\mathcal C_h}
                               \rho_{F_{h,\gamma}}(M).              \tag{2}
 \end{aligned}
$$
The error is uniform over those choices. Each $\rho$ is the density of the **whole** limiting reflected measure. Thus the liminf in the earlier criterion equals $(\sqrt\pi/u)\inf_{\mathcal U}\mathcal D_{\mathcal U}(M)$, taking all product ultrafilters along allowed period and mesh subsequences. For each fixed $n$, successive lower limits can be attained this way by selecting the mesh subsequence separately at each period and then selecting periods. Conversely each product choice gives at least that lower limit. The uniform error then gives the assertion even if the minimizing choice changes with $n$.

**What is missing.** The bound proves finiteness. We still need zero at some common $M>0$. The support of the unprojected measure may be larger than that of the primary fields. Section 4 gives a test for which that ambiguity disappears, using the additional primary and sampling inputs. Section 5 explains why (1) alone cannot establish a gap.

## 2. Proof of the upper estimate

For a complex reading $F$ write $p_j=\mathbb E[(\Theta F)\tau_j F]$. With $c_{n,j}$ the coefficients of $q_n(x)=[1-(x-u)^2]^n$, put $J_n(F;M)=\sum_{j=0}^{2n}c_{n,j} p_j$. At finite cutoff the positive thermal representation gives $J_n\ge0$ for even $n$ once all the insertions fit. Negative energy differences at finite period are allowed. Fix $n$ before the physical limits.

For $|F|\le1$, in any common ordered limit we have
$$
       \lim_{\mathcal U}J_n(F;M)
         =\int_{[0,1]} [1-(x-u)^2]^n\,d\eta_F(x),\qquad x=e^{-E}.
$$
Indeed all fixed moments are bounded in absolute value by one, and the next moment controls the high-$x$ tail at each fixed degree. The limiting measure has mass at most one with possible endpoint atoms. See [thermal domination](WILSON_THRESHOLD_DENSITY.md#2-the-spectral-measure-in-the-projected-subspace). At an interior $x$ its density is $f_F(x)=\rho_F(-\log x)/x$. On a fixed compact neighborhood of $u$ inside $(0,1)$ this is uniformly bounded and uniformly Hölder of exponent $1/2$ by [the two-axis result (1)](WILSON_AXIAL_MELLIN.md#1-result-and-inputs).

Outside $|x-u|\le r$ in that neighborhood the scaled integral costs at most $\sqrt n(1-r^2)^n$. Inside it, replacing $f_F$ by its value at $u$ costs at most
$$
       C\sqrt n\int_{\mathbb R}|v|^{1/2}e^{-nv^2}dv
                      = C\Gamma(3/4)n^{-1/4}.
$$
The integral for the constant can be extended to $[-1,1]$ in $v=x-u$ at exponentially small cost. Its scaled value is $\sqrt n\,\mathrm B(1/2,n+1)=\sqrt\pi+O(n^{-1})$ by the beta integral and Stirling's formula. This proves the expansion for each reading. All constants can be taken uniform on compact positive target intervals. To obtain (2) sum the nonnegative weighted averages. Extending the density sum beyond $n$ costs $O(2^{-n})$. For (1), a cutoff-dependent near-maximizer is itself a permitted local reading at each fixed $n$.

For an alternative to the Mellin estimate for just (1) and (2), take the full cone from [the earlier spectral comparison](WILSON_SPECTRAL_ROUNDNESS.md#1-claim) and use [the compact source formula (6)](WILSON_EXTERIOR_MASS_SOURCE.md#5-low-energies-and-what-vanishing-at-zero-can-miss). It gives the same uniform Hölder control directly. Indeed the square root in the radius is uniformly Hölder of exponent $1/2$ on compact energy intervals, the amplitude and its first derivatives are uniformly bounded there, and the total reference measure is at most eight for each reading. This route also gives $\rho_F(E)\le C_{B,M}E$ down to zero.

## 3. Uniform approximation of bounded readings at a specified energy

In addition to §1, take the [local posterior and calendar assumptions](WILSON_ALIGNED_PRIMARY.md#1-what-the-issue-is), alignment under site reflection, disjoint forward cones, [gauge covariance and the final noise law](WILSON_BLOCKED_LOOP_READINGS.md#3-which-symmetries-can-be-erased-on-a-strip). Fix boxes $B_1\Subset B_0\Subset B$ in positive time. Use the [finite lists (1)](WILSON_FINITE_WALK_WINDOW.md#1-the-test) for $B_0$ with the upper noise bound chosen at least one. For all sufficiently large $h$, every fine $|F|\le1$ in $B_1$ admits a linear combination $Z_h$ of the conditional readings of walks in $\mathcal C_h$ with $\|Z_h\|_\infty\le 2$ and
$$
 \boxed{\displaystyle
    \|F-Z_h\|_\theta^2\le C_B e^{-c_B D_h/b_h^{80}},\qquad
    \sup_{E\in I}|\sqrt{\rho_F(E)}-\sqrt{\rho_{Z_h}(E)}|
                           \le C_{B,I}e^{-c'_B D_h/b_h^{80}} .}     \tag{3}
$$
The first estimate holds on all sufficiently large cubes with $N>h$ satisfying the assumptions. The second is on their common ordered limits for every fixed compact $I\Subset(0,\infty)$. The coefficients can depend on the observation, mesh and period. The products of coefficients in a diagonal pairing matter. Taking only the arithmetic average of the individual diagonal probabilities need not implement this approximation.

**Proof.** In [the proof of the two-channel comparison](WILSON_ALIGNED_PRIMARY.md#2-compactness-of-the-local-reflected-unit-ball-of-bounded-readings), retain $U_h$ itself, not just the two boxes of its restriction. This is allowed by V14, which retains the complete coarser field at each replacement. Choose the enlargement so the two kernels read only $Y=U_h|_{B_0}$ and its reflection $Y^-$. The joint law of these and the two fine restrictions $X,X^-$ is within $\delta_h$ of the product of two such kernels over the true coarse law, with $\delta_h$ as in (2) of that proof. Marginalizing shows that each kernel differs in mean TV by at most $\delta_h$ from its true local conditional law. Use those two true conditionals instead, increasing the error to at most $3\delta_h$. They are reflected versions by the joint symmetry. Let $f(Y)=\mathbb E[F(X)\mid Y]$ and $G(U_N)=\mathbb E[f(Y)\mid U_N]$.

With the true fine and coarse fields coupled, the reflected square of $F-G$ is the expectation of the product of the two reflected residuals $F(X)-f(Y)$ and its reflected conjugate. This uses the actual conditional independence of the two forward samplings given $U_N$ because their read cones are disjoint. Under the comparison law that product has zero expectation by conditional centering and independence. Its modulus is at most four, giving
$$
                  \|F-G\|_\theta^2\le24\delta_h .                    \tag{4}
$$

Average $f$ over all vertex gauges in the coarse box. Lifting to the fine vertices changes $G$ by a vector of reflected norm zero, since it preserves its pairing with every opposite-side reading by fine gauge invariance. This holds even for noninvariant $F$. Apply the [degree and length bounds](WILSON_FINITE_WALK_WINDOW.md#2-a-degree-bound-from-the-last-sampling-noise) to the average. For input sup norm one the error in conditional expectation is at most $e^{2A_h}2^{-(d_h+1)}\le e^{-A_h}$, where $A_h=s_h K_h\ge s_h\gtrsim_{B_0} D_h^4$. Thus the output $Z_h$ has sup norm at most $1+e^{-A_h}$ and satisfies the first bound of (3). For the second apply [the logarithmic estimate](WILSON_AXIAL_MELLIN.md#1-result-and-inputs) to $F-Z_h$ with $L=3$ and the first bound as $d_0$. The logarithm costs only a polynomial which is absorbed by decreasing $c'_B$. The square root of the density is a seminorm at each positive energy by positivity, polarization and continuity. This proves (3).

This also gives a quantitative finite-dimensional approximation in the full limiting reflected space. For example choose $h$ so $D_h/b_h^{80}$ exceeds a sufficiently large constant times $\log(2/\epsilon)$. The image of the sup norm ball is then within $\epsilon$ of the corresponding finite span, both in reflected norm and in each density seminorm on $I$. The dimensions may grow very rapidly as $\epsilon\downarrow0$.

## 4. Choosing coefficients that recover the primary measure

Now add the assumptions of [exact reflected diagonals](WILSON_ALIGNED_PRIMARY.md) and the [common-zero and selection theorem](WILSON_ONE_ENERGY_GAP.md). Use a countable total family of strict words $A$ in $B_1$ on the union of the embedded grids with spanning labels. Fix one word on one grid once and for all. Its positions stay exactly the same for every higher retained level. Write $A_N$ for the true lattice word.

At each sufficiently high retained level $h$ use the actual [product prescription](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md#1-approximation-statement) for this word. Before taking the forward conditional average, gauge average that prescription, project it in product Haar onto polynomials of total degree at most $d_h$ and express the result by the [finite list of single walks](WILSON_FINITE_WALK_WINDOW.md#3-a-degree-bound-gives-a-length-bound). Take the conditional average to produce a complex linear combination $W_h$ of the $F_{h,\gamma}$. These coefficient choices are independent of the target energy and the filter degree. They can depend on $P,N$ at fixed $h$. In $J_n(W_h;M)$ one keeps all mixed terms of this one combination.

For any compact positive target interval $I$, for all sufficiently large $h$ depending on the word, and uniformly over the allowed limiting choices,
$$
 \boxed{\displaystyle
      \sup_{E\in I}|\sqrt{\rho_{W_h}(E)}-\sqrt{\rho_A(E)}|
             \le C_{A,I} b_h^{27}\exp(-b_h^{19}/4).}               \tag{5}
$$
Here $\rho_A$ is the strict **unselected continuum** density. It follows in particular that
$$
 \boxed{\displaystyle
 \lim_{\substack{n\to\infty,\ n\ {\rm even}\\ h\to\infty}}
       \sqrt n\,\lim_{\mathcal U}J_n(W_h;M)
             = \sqrt\pi e^M \rho_A(M).}                             \tag{6}
$$
The error is uniform over choices of the common ordered limit for each pair $h,n$. Both successive lower limits and successive upper limits give the same conclusion. The mesh and period limits are always taken at fixed $h,n$ first. **No rate relating $h$ and $n$ is needed.** The two remaining limits can also be taken in either order.

**Proof.** By [the reflected comparison (1)](WILSON_REFLECTED_GRID_ERROR.md#1-setup), the gauge observation in §3 and the [polynomial error (4)](WILSON_FINITE_WALK_WINDOW.md#2-a-degree-bound-from-the-last-sampling-noise), for a word of length $k$,
$$
       \|W_h-A_N\|_\theta\le 2 e^{-b_h^{19}/4},\qquad
             \|W_h\|_\infty\le e^{k b_h^{27}}+1                    \tag{7}
$$
on the required tails. For $\Delta_h=W_{h+1}-W_h$ use (1) of [the density bound](WILSON_AXIAL_MELLIN.md#1-result-and-inputs) with $d_0=16e^{-b_h^{19}/2}$ and $L=2e^{k b_{h+1}^{27}}+2$. The calendar has $b_{h+1}\le C b_h$ and $b_{h+1}-b_h\ge \xi\log3$. Consequently
$$
       \sup_I\sqrt{\rho_{\Delta_h}}
                 \le C_{A,I} b_h^{27}e^{-b_h^{19}/4}.               \tag{8}
$$
This is summable with tail bounded by a constant times its first term. The density seminorm therefore gives uniform convergence of $\sqrt{\rho_{W_h}}$ on $I$. Its limit is $\sqrt{\rho_A}$. Indeed the full measure of $A_N$ converges in moments to that of $A$ by (1) of [the diagonal argument](WILSON_ALIGNED_PRIMARY.md#1-what-the-issue-is). At each fixed moment the difference between the two pairings of $W_h$ and $A_N$ goes to zero with $h$ by Cauchy–Schwarz, the uniform norm bounds and (7). For positive delays, translation is a contraction on these limiting vectors, as follows from the thermal moment support $x\in[0,1]$ applied jointly to the bounded readings and the separated true words. Equivalently use [the positive delayed comparison](WILSON_REFLECTED_GRID_ERROR.md#1-setup) and the sup error of polynomial replacement directly. Compact moment determinacy on $[0,1]$ identifies the limiting measure. Continuous densities agreeing in measure agree pointwise in the interior. This proves (5).

For uniformity in $h,n$, in the limiting measure on $[0,1]$ all multipliers $0\le q_n\le1$ are contractions. The total masses of the $W_h$ measures are uniformly bounded by (7) and separation. On a compact neighborhood of $M$, the densities differ from $\rho_A$ by at most $C_{A,I} b_h^{27} e^{-b_h^{19}/4}$ by (5). Take $I$ slightly enlarged if needed. The integral kernel after multiplication by $\sqrt n$ has bounded mass there. Outside that neighborhood the error is at most $C_A\sqrt n (1-r^2)^n$ for some $r>0$ as in §2. Continuity at $M$ for the fixed $\rho_A$ gives (6). At fixed $n$ use moment convergence, and at fixed $h$ use §2 with its own sup norm, to get the iterated versions.

**Consequence.** The vanishing of (6) at one common $M>0$ for every embedded word in the family is equivalent to the unselected strict space having no spectrum in $(0,M)$. To pass from embedded words to all words use density of grid placements in the three rotation graph norms and the [energy seminorm](WILSON_QUADRANT_CORE.md#4-the-energy-inequality-on-a-larger-domain). Apply the common-zero argument in $B_1$ and totality. Conversely absence in that interval implies vanishing at $M$ by continuity from below. The [phase and continuation inputs](WILSON_SELECTED_HOLE.md) give the selected gap in the forward direction. No converse from a gap in only one selected phase is asserted.

For a version of (5) with an extra $\sqrt E$ gain all the way down to zero, use [the eight displaced diagonal estimates](WILSON_EXTERIOR_MASS_SOURCE.md#7-a-quantitative-use-for-the-loop-measurements). This requires the additional alignment and rotated-word comparisons stated there.

## 5. Why the critical rate is insufficient

For a massless scalar at positive Euclidean padding with spectral measure $E e^{-aE} dE$, $a>0$, formula (2) for one reading has leading coefficient $\sqrt\pi M e^{(1-a)M}>0$ at **every** positive target. For a gapped one-particle model $\sqrt{(E^2-m^2)_+}e^{-aE}dE$, it is zero for $M\le m$ and positive for $M>m$. At $M=m$ the density grows like the square root of the distance above the threshold, so $\sqrt n J_n$ itself can be of order $n^{-1/4}$. A uniform improvement of that error exponent would need additional hypotheses. These are examples of spectral shapes, without a claim that the Wilson vacuum realizes either one.

For an abstract sector check, take the orthogonal direct sum of these two models for $m>M$ and let the primary sector be the massive one. A vector with a nonzero massless component passes the $O(n^{-1/2})$ bound and fails the zero test despite the gap in the designated sector. Choosing combinations converging to the primary vector removes this particular obstruction by (5). This direct sum illustrates the logical issue with interpreting the original sufficient criterion as necessary. It is not an example of a Wilson scaling limit.
