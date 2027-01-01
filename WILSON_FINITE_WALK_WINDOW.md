# A finite list of walks per resolution and a test at one energy

30 December 2026 (New York) · Conditional proof for review · [Fixed walks](WILSON_SINGLE_WALK_SPECTRUM.md) · [One energy](WILSON_ONE_ENERGY_GAP.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The test

Use the assumptions of [the single-walk argument](WILSON_SINGLE_WALK_SPECTRUM.md#3-the-projected-space-generated-by-the-walks), [the common-zero theorem](WILSON_ONE_ENERGY_GAP.md#1-statement) and [selection](WILSON_SELECTED_HOLE.md#1-the-claim-and-the-precise-input), all on the same family. In particular use the graph convergence and uniform two-sided rotation bounds of [the local projection](WILSON_LOCAL_PROJECTION.md). We use the explicit final noise law below. Neither a gap nor the companion infrared estimate M27 is assumed.

Take the full connected grid graph $\Gamma_h$ of the inner rectangular box $B_0$ at retained resolution $h$, with $v_h$ vertices and $s_h$ unoriented edges. Choose a root and a spanning tree. Use sufficiently large $h\ge h_0$ that all input cones lie in $B$ and the fixed-calendar conditions hold. Let $K_h$ be any uniform upper bound on the concentration of each link at the last sampling step, for example the [bound $C_5 L_h$](WILSON_BLOCKED_LOOP_READINGS.md#4-rounding-on-a-marginal-with-a-long-range-action). With $b_h$ in the [grid convention](WILSON_REFLECTED_GRID_ERROR.md), put
$$
 A_h=s_h K_h,\quad R_h=h b_h^{27},\quad
 d_h=\lceil8(A_h+R_h+1)\rceil-1,\qquad
 L_h^{\rm walk}=(2v_h-1)d_h .                                      \tag{1}
$$
Use all closed walks at the root of length at most $L_h^{\rm walk}$ including the empty walk, a finite list $\mathcal C_h$. One can restrict further to words of at most $d_h$ fundamental loops from the tree, including inverses. This bound is intentionally coarse.

For any fixed target energy $M>0$ in physical units put $u=e^{-M}$. For even $n$ form the polynomial and the actual finite-cutoff numbers
$$
 \begin{aligned}
   q_n(x)&=[1-(x-u)^2]^n=\sum_{j=0}^{2n} c_{n,j}x^j,\\
   J_{h,n}&=\frac1{|\mathcal C_h|}\sum_{\gamma\in\mathcal C_h}
        \sum_{j=0}^{2n}c_{n,j}\,
             \mathbb E[(\Theta F_{h,\gamma})\,\tau_j F_{h,\gamma}],\\
   T_n&=\sum_{h=h_0}^n 2^{-h}J_{h,n}.
 \end{aligned}                                                      \tag{2}
$$
Here $F$ is the [conditional half-trace of a single sampled walk](WILSON_SINGLE_WALK_SPECTRUM.md#1-the-remaining-wilson-test). All time translations are in whole physical units. For each fixed $n$ use $N>n$ and periods $P$ large enough to separate the copies at all delays. The fine thermal representation gives $J_{h,n}\ge0$ since $q_n(x)\ge0$ for all real $x$ when $n$ is even. Individual time coefficients can have either sign.

A sufficient Wilson estimate for selected mass at least $M$ is
$$
 \boxed{\displaystyle
       \liminf_{n\to\infty,\ n\ {\rm even}}\sqrt n\,
         \liminf_{P\to\infty}\liminf_{N\to\infty}T_n=0 .}            \tag{3}
$$
All limits follow the specified extraction. This is one scalar sequence with no supremum over events and no required exponential rate. The number of walks can be extremely large, and their length bound grows with resolution. **The vanishing in (3) remains open.** Small values at finitely many resolutions or delays would not establish it.

**Further estimate.** The [two-axis calculation](WILSON_LOOP_DENSITY.md) under the additional pressure and transfer assumptions bounds this particular statistic by $O(n^{-1/2})$ and identifies its leading coefficient. The required vanishing in (3) is stronger. The [matched combinations](WILSON_LOOP_DENSITY.md#4-choosing-coefficients-that-recover-the-primary-measure) remove possible extra spectral weight from the chosen primary test.

## 2. A degree bound from the last sampling noise

Fix $h$ and abbreviate $A=A_h$, $R=R_h$, $d=d_h$, $k=d+1$. Use product probability Haar $\sigma$ on $\Gamma_h$. Suppose $f$ is any gauge-invariant measurable function bounded by $e^R$, possibly varying with the input cutoff and period. As in [the gauge averaging argument](WILSON_SINGLE_WALK_SPECTRUM.md#3-the-projected-space-generated-by-the-walks), the prescribed approximations can be averaged over gauges before this step without changing their projected vectors.

Let $P_d$ be orthogonal projection in $L^2(\sigma)$ onto the restrictions of polynomials of total degree at most $d$ in real quaternion coordinates of the links. This subspace is finite dimensional. Vertex gauges act by real linear orthogonal transformations on each edge and preserve $\sigma$. Thus $P_df$ is invariant, with a continuous representative, and $\|P_df\|_2\le e^R$.

Given the inputs and tags of the final sampling step, the conditional output density on the graph is $e^{S(U)}/Z$ with
$$
       S(U)=\sum_{e}\kappa_e\operatorname{Re}(U_e Q_e^{-1}),
       \qquad |S|\le A,\qquad Z\ge e^{-A}.
$$
Here $Q_e$ are predicted centers. The degree-$d$ Taylor polynomial of the exponential, divided by the same $Z$, has uniform error at most $e^{2A}A^k/k!$. The same bound holds on mixing over inputs and tags conditional on the original fine field. Orthogonality to this polynomial and Cauchy–Schwarz therefore give
$$
 \left\|\mathbb E[(f-P_df)(U_h)\mid U_N]\right\|_\infty
       \le e^{R+2A}\frac{A^k}{k!}
       \le e^{R+2A}2^{-k}\le e^{-R}.                               \tag{4}
$$
Indeed $k!\ge(k/e)^k$, $k\ge 2eA$, and $k\log2\ge2R+2A$. This controls the error **after sampling**, even for a discontinuous prescription $f$. No uniform approximation to a discontinuous function by polynomials was used.

## 3. A degree bound gives a length bound

Set tree links to the identity by vertex gauges. Each remaining oriented chord now stores its based holonomy along the tree out, across the chord, and back on the tree. Its length is at most $2v_h-1$. Restricting the invariant polynomial to this slice does not raise its degree. The remaining symmetry simultaneously conjugates the chord quaternions $(a_i,w_i)$, acting by one rotation on all $w_i\in\mathbb R^3$.

For clarity, a rotation-invariant polynomial of degree at most $d$ in these variables is a linear combination of products of $a_i$, dot products and signed triple products using at most $d$ chord occurrences. To see this, average each monomial over a random oriented orthonormal frame $(r_1,r_2,r_3)$. Take $r_1$ uniform on the sphere, $r_2$ uniform on the circle perpendicular to $r_1$, and $r_3=r_1\times r_2$. Moments of linear forms on a uniform unit sphere in a subspace are zero in odd degree and linear combinations of pairings of projected dot products in even degree. This follows by polarizing the identity that the moment of a single linear form of degree $2j$ is a constant times its projected squared norm to power $j$.

Replace $r_3\cdot w$ by $r_2\cdot(w\times r_1)$. Integrating over $r_2$ gives products of $v\cdot w-(v\cdot r_1)(w\cdot r_1)$ or $r_1\cdot(v\times w)$, up to signs, by the vector product identities. The remaining average over $r_1$ pairs vectors and cross products. Pairing two cross products gives a difference of two products of dots. Pairing a cross product and a vector gives a triple. Every occurrence of an input vector is counted once throughout.

The [quaternion formulas](LOCAL_QUANTUM_GEOMETRY.md#5-recovering-the-gauge-connection-from-closed-walks) express each of these factors by half-traces and products of half-traces without increasing the occurrence count. The [two-loop identity](WILSON_SINGLE_WALK_SPECTRUM.md#2-why-single-walks-carry-joint-information) then expands each product into single based words, still without increasing that count. This proves the bound (1).

At fixed $h$ there is a constant $C_h<\infty$ such that the coefficient vector expressing any such $P_df$ in the list has Euclidean norm at most $C_h$, uniformly in $N,P$. Indeed choose once a linear right inverse on the finite-dimensional image of the list in $L^2(\sigma)$, and use $\|P_df\|_2\le e^R$. One may take $e^R$ divided by the smallest nonzero singular value of this map from coefficient space. No uniform lower bound on that singular value as $h$ grows is required.

## 4. A fixed list must see the target if the selected gap is smaller

Suppose the selected spectrum meets $(0,M)$. By the [common-zero theorem](WILSON_ONE_ENERGY_GAP.md) some strict point word $W$ in a still smaller $B_1\Subset B_0$ has $\rho_W(M)>0$ in the unselected space. Take a compact interval $I$ with $M$ in its interior, contained in $(0,\infty)$, such that $\sqrt{\rho_W(E)}\ge4\delta>0$ on $I$.

For this fixed word and large $h$ the [primary approximation](WILSON_LOCAL_PROJECTION.md#5-convergence-of-the-primary-approximations-on-a-fixed-box) uses a function $f$ bounded by $e^{k_W b_h^{27}}$ by [the product estimate](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md#1-approximation-statement), where $k_W$ is the number of insertions. Use $h\ge k_W$. Gauge average as above. The projected conditional reading converges to $W$ in all three rotation graph norms uniformly over ordered limiting choices.

Now replace $f$ by $P_{d_h}f$. The fine reading of the difference has sup norm at most $e^{-R_h}$ by (4) and read cone in $B$. Its projection $D$ has $\|e^{\pm\theta K_i}D\|\le e^{-R_h}$ for all three rotation generators at a common fixed angle $\theta>0$, by [the rotation bound](WILSON_LOCAL_PROJECTION.md#1-summary). In particular $\theta\|K_iD\|\le\sqrt2 e^{-R_h}$ by scalar spectral calculus. Thus the new projected reading $Y_h$ still converges to $W$ in these graph norms. The [density seminorm inequality](WILSON_QUADRANT_CORE.md#4-the-energy-inequality-on-a-larger-domain)
$$
        \big|\sqrt{\rho_{Y_h}(E)}-\sqrt{\rho_W(E)}\big|^2
           \le E^{-1}\sum_i \|K_i(Y_h-W)\|^2
$$
gives $\sqrt{\rho_{Y_h}}\ge2\delta$ on $I$ for one sufficiently large **fixed** $h$, simultaneously for all ordered limits. This is the step where plain density in the Hilbert space would be insufficient.

Take any such common limit. The coefficient vector of §3 has a limit along the same ultrafilter since it belongs to a fixed finite-dimensional bounded ball. The readings have norm at most one for each walk, so
$$
        Y_h=\sum_{\gamma\in\mathcal C_h} a_\gamma\,\mathcal P F_{h,\gamma},
            \qquad \sum_\gamma|a_\gamma|^2\le C_h^2 .
$$
The triangle inequality for the density seminorm and Cauchy–Schwarz yield
$$
       \sum_{\gamma\in\mathcal C_h}
                 \rho_{\mathcal P F_{h,\gamma}}(E)
                   \ge 4\delta^2/C_h^2,\qquad E\in I .              \tag{5}
$$
The coefficients may vary with the common limiting choice. The right side and list do not. In particular one need not find a walk which works individually for every limiting choice.

## 5. The averaging step

The [thermal domination](WILSON_THRESHOLD_DENSITY.md#2-the-spectral-measure-in-the-projected-subspace) after taking the common limit, with $x=e^{-E}$, now gives at each fixed even $n\ge h$
$$
 \lim_{\mathcal U} T_n\ \ge\
 \frac{2^{-h}\,4\delta^2}{|\mathcal C_h| C_h^2}
                \int_I [1-(e^{-E}-u)^2]^n\,dE .                   \tag{6}
$$
Only the one list at the chosen $h$ is needed. All other contributions are nonnegative. The bound holds for every common ordered ultralimit with constants independent of that choice. It therefore holds for the successive lower limits in (3), by choosing periods approaching the outer lower limit and at each period meshes approaching the inner lower limit. This argument is applied afresh for each fixed $n$ before taking $n\to\infty$.

With $z=\sqrt n(e^{-E}-u)$, the integral multiplied by $\sqrt n$ tends to $\sqrt\pi/u$. Indeed the transformed kernel is bounded by $e^{-z^2}$, the Jacobian factor $1/e^{-E}$ is bounded on $I$, and the transformed intervals exhaust the real line. Hence the left side of (3) is strictly positive if the selected spectrum meets $(0,M)$. This proves the stated conditional implication.

The same argument shows that the [fixed walk exponential test](WILSON_SINGLE_WALK_SPECTRUM.md#1-the-remaining-wilson-test) can be restricted to the lists (1). For a single common limit one can instead ask for a zero lower limit of $\sqrt n$ times the individual filtered return separately for each listed walk. In that case (5) at $M$ and continuity force at least one walk with strictly positive limiting lower bound whenever the selected gap is smaller. The subsequence of delays may differ across walks in this individual version.

## 6. What still needs a dynamics argument

All observations in (2) use the same forward sampler on two conditionally independent copies, and the Wilson measure supplies their joint input law. The polynomial filter is nonnegative in the spectral variable. Its evaluation in terms of time correlations can involve severe cancellation. The [exact arithmetic checks](scripts/wilson_local_probe.py) compare the time sum with integration of the shifted polynomial on two uniform bands. At $u=1/3$, $n=128$, the [scaled averages](data/wilson_local_probe.json) are $1.76728$ for uniform $x\in[0,1]$ and $0.00512$ for uniform $x\in[0,1/8]$. Their limits are $\sqrt\pi$ and zero respectively. They supply no decay estimate for the Wilson input law. The window narrows at a fixed positive energy while the mesh limit and then the period limit are taken at each fixed degree. A fixed finite box with an isolated spectrum could miss the target for purely discrete reasons.
