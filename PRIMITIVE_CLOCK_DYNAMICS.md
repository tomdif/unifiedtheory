# Which winding holds the shapes together?

18 December 2026 · UnifiedTheory · [Previous square model](COLLECTIVE_SHAPE_MOTION.md) · [Experiments](scripts/primitive_clock_dynamics.py) · [Run data](data/primitive_clock_dynamics.json) · [Lean bridge](experiments/clock_flux/ClockFlux.lean)

**Two directions connect the workstreams.** Starting from the clock, a local preference for a one-step change of winding selects the reciprocal radius products in the previous calculation. Starting from the square Hamiltonian, an observer with normalized transition scores at one positive time can reconstruct the unmarked chain and its arithmetic. The second direction needs no measured values after normalization, only within-row comparisons. The first direction needs a physical preference for the neighboring winding. The arithmetic alone supplies no such force.

An ordinary spring in the new score selects a point along the supposedly free collective path at high stiffness. A reversible dynamics with the same local preference keeps a mobile coordinate. I give a sufficient stiffness schedule for recovery of the old transfer, a calculation of the extra density left by the fast modes, and two ways of mistaking the second winding for the first.

## 1 · What the other workstream actually added

This study uses the expanded [Clock repository at commit 0ac3adf](https://github.com/tomdif/the-clock-with-one-button/tree/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b), especially the [chain after 09:58](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/README.md#take-away-the-clock) and the later comparison with three reports about two coins. The original [film analysis in UnifiedTheory](CLOCK_FILM_UNIFIEDTHEORY.md) predates these additions.

| Result from the clock work | Use here |
|---|---|
| [Two buttons meet once exactly when their integer lap counts differ by one](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/Chain.lean#L1414) | There is a label-free test for the primitive change. It treats both directions equally. |
| [The unmarked line recovers the arithmetic of translations](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/Chain.lean#L1317) | Identify a chain of flux sectors from observations. Its integer action is intrinsic. Choosing coordinates for the points still requires an origin and orientation. |
| [The three coin reports and interval measurement](https://github.com/tomdif/the-clock-with-one-button/tree/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/research/IncidenceReadout) | The two bit reports and their parity give three marks. The failure of a specified operation to preserve an intersection gives one interval. Its peak along the supplied prime channel encodes divisibility depth. |
| [One setting with independent increasing rulers](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/research/IncidenceReadout/Ordinal.lean#L43) | The arithmetic construction keeps all top ties per anchor and all prime channels. Here one heat matrix replaces those channels. Its rows can lack ties, so we need the different comparison in §6. |
| [Prime powers and the 72-step experiment](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/Chain.lean#L1269) | The recovered infinite chain gives the depth at each prime by the imported theorem. A separate 73-state test recovers a path of length 72 and factors that distance. |
| [Scrambled report and recognition tests](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/Chain.lean#L1363) | An aligned relabeling is harmless. Omitted sectors, mixed step sizes and independent misalignments require explicit controls. |

The other workstream's finite incidence script replayed 32,000 cases, including 1,440 positive intervals. It recovered 30 edges on 31 points and found the extra neighbors 2, 4, 8 and 16 after one swap. Those are controls for its incidence construction. The imported portable theorem in this study is the chain theorem. The separate research proof involving the arithmetic archive was read as background and was not rebuilt here. No identification of that archive with the physical shape space is assumed.

## 2 · A measured clock gives the old product without specifying it in the reward

In the [disk frame](SHAPE_CLOCK_CONNECTION.md), take radii $r_i,r_j$ in $(0,1)$ with $p=r_i r_j$, $u=p^2$. Sweep the relative azimuth $\phi$ of a **probe** through a circle. The running bend used for the thermal link is a separate static label. The scalar ground overlap $h$ and unit phase $U$ satisfy

$$
 hU=\frac{\sqrt{(1-r_i^2)(1-r_j^2)}}{1-p e^{i\phi}}.
$$

A common inward contraction of all nonzero radii always improves the old scalar overlap on distinct endpoints. Indeed $1-h^2=s|z_i-z_j|^2/|1-s\bar z_j z_i|^2$ after scaling the radii by $\sqrt s$. The derivative of the scalar fraction has the sign of $1-s^2|z_i z_j|^2$. With a connected pin the scalar potential $-3\sum\log h$ has its unconstrained global minimum at collapse. The frozen ring trace is also maximized at zero twist, which the collapsed state realizes. This rules out the proposed nonzero radius as a consequence of **these static weights alone**. Entropic, kinetic and boundary effects remain distinct questions.

Now normalize the scanned complex response in $L^2(d\phi/2\pi)$. Send in a winding $m$. The normalized outgoing angular function is

$$
 e^{im\phi}\,\frac{\sqrt{1-u}}{1-\sqrt u\,e^{i\phi}}
 =\sqrt{1-u}\sum_{j\ge0} u^{j/2}e^{i(m+j)\phi}.
$$

Consequently the squared norm in the one-meeting neighbors of the input is exactly

$$
 P_{\rm near}=(1-u)u=\frac14-\left(u-\frac12\right)^2.
 \tag{1}
$$

The reversed scan sends $j$ to $-j$ and gives the same neighborhood score. A normalized response can be interpreted as a conditional spectral distribution. This calculation supplies no deterministic unitary that implements the normalization for free. The new physical rule favors weight in the one-meeting channel of a probe. It is an explicit coupling choice and requires a shared winding reference. A single sampled complex number at one azimuth cannot measure (1).

At the optimum $r_i r_j=1/\sqrt2$. The first and second nonconstant powers there are $1/4$ and $1/8$. The intensity scan gives a second way to recognize the neighbors since the normalized lag-$m$ Fourier coefficient of $|hU|^2$ equals $p^{|m|}$. Thus the best distinct lag is one. The script computes these quantities from the real Gaussian overlaps on five pairs of radii with 512 azimuths each, independently of this geometric-series derivation.

For the two active edges $A-B-C$ define $u=r_A^2r_B^2$, $v=r_C^2r_B^2$, $b=r_B$. Up to a constant, rewarding the two neighboring channels gives

$$
 V=(u-1/2)^2+(v-1/2)^2,\qquad
 r_A=r_C=\frac1{\sqrt2\,b}\quad\text{on the minimum set}.
 \tag{2}
$$

With $R=2^{-1/4}$ and $b=R e^{-t}$ the outer radii are $R e^t$. Linearizing in logarithmic radius, each edge measures the **sum** of its two errors. On a connected bipartite graph this leaves the alternating mode. An odd cycle forces its amplitude to zero. The three shape sites and their graph are supplied. The neighboring **winding** graph is the one reconstructed from the film. They play different roles.

Two negative controls matter.

* Rewarding unnormalized first harmonic power gives $r_i^2(1-r_i^2)r_j^2(1-r_j^2)$. Each radius separately prefers $1/\sqrt2$ and the product is $1/2$. The freely alternating coordinate is lost.
* Calling a two-step change elementary gives $(1-u)u^2$. Its unconstrained maximum is $4/27$ at $u=2/3$, since the deficit is $(u-2/3)^2(u+1/3)$. In the finite numerical box below this maximum lies outside the box. The comparison concerns the full disk.

## 3 · Why a bare quantum spring is insufficient

Use hyperbolic radial arclength $s_i=2\operatorname{atanh} r_i$. In these coordinates the radial kinetic metric is Euclidean. Take the box

$$
 .76<b<.96,\qquad .25<u,v<.5625.
$$

It stays inside the open disk and contains an open neighborhood of the entire minimum line between the $b$ ends. The equalities in (2) are never imposed on the three moving coordinates. Put Dirichlet conditions at the two $b$ ends and reflecting conditions on the four transverse faces. Keep the bend $\lambda$ fixed during one trace. Its ordinary bounded scalar potential in this box is

$$
 S_\lambda=-3\log\frac{(1-u/b^2)(1-b^2)(1-v/b^2)}
 {|1-\sqrt u\,e^{i\lambda}|\,|1-\sqrt v\,e^{i\lambda}|}.
 \tag{3}
$$

First try $-\Delta_s+\Lambda V+S_\lambda$ with unit mobility. At a point of (2), set $A=-\log R$, $a=\sinh(A-t)$, $c=\sinh(A+t)$. The two gradients of $u,v$ in the $s$ coordinates are $(a,c,0)$ and $(0,c,a)$. The Gram matrix has eigenvalues $a^2$ and $a^2+2c^2$. The transverse harmonic ground energy divided by $\sqrt\Lambda$ is therefore

$$
 W(t)=a+\sqrt{a^2+2c^2}.
 \tag{4}
$$

Both inputs to the Euclidean norm are positive convex functions on this interval, and $a$ is strictly convex. Thus $W$ is strictly convex. Its derivative at zero is $\cosh A\,(-1+1/\sqrt3)<0$ and the derivative is positive at the upper end. The unique minimum is at $t\simeq 0.05314$, with $b\simeq 0.79738$. Its value is about 0.46512 versus 0.47580 at the symmetric point.

**Localization argument.** The leading ground energy really is $\sqrt\Lambda\min W+o(\sqrt\Lambda)$ in the stated scalar model. To see this put $h=\Lambda^{-1/2}$ and divide the operator by $\Lambda$. The zero set in the $s$ coordinates is a smooth line with a uniformly positive normal Hessian. Work in ordinary orthonormal normal coordinates along this line, extending it a little beyond the Dirichlet ends. In a tube of radius $h^{2/5}$ the metric and volume factor differ from the product by $O(h^{2/5})$. Taylor's remainder in $V$ is $O(h^{6/5})$. Split the tube and its exterior with a smooth quadratic partition, and localize the tangential coordinate into intervals of the same length. The sum of the gradient penalties is $O(h^{6/5})$. On each interval the quadratic normal coefficients change by $O(h^{2/5})$. Extend the Dirichlet pieces by zero and use the two flat oscillator bounds, discarding the nonnegative longitudinal gradient. Outside the tube the potential is at least a constant times $h^{4/5}$, larger than order $h$. The transverse reflecting faces are outside the tube. This gives the lower estimate, also with $W$ retained locally. A cutoff transverse Gaussian of width $\sqrt h$ and a tangential packet of width $h^{2/5}$ at the minimum give the matching upper estimate. The bounded scalar term is $O(h^2)$ after rescaling. The strict minimum forces asymptotically all ground-state mass into any fixed neighborhood of that one point. Related issues occur in [Wachsmuth and Teufel's analysis of constrained quantum systems](https://arxiv.org/abs/0907.0351).

This argument is for the ordinary spring in the scalar cell. It is a warning about trying to deduce a mobile curve solely from a classical minimum. It is not a no-go theorem for every kinetic energy.

## 4 · A soft coordination law that retains motion

A possible microscopic choice is reversible diffusion favoring the measured nearest-winding power. Use the weight $w_\Gamma=\exp(-\Gamma V)$ and take the scalar kinetic energy with quadratic form

$$
 \int \left(\lvert\nabla_s f\rvert^2+S_\lambda |f|^2\right)
             w_\Gamma\,ds_A\,ds_B\,ds_C
 \quad\text{in }L^2(w_\Gamma\,d^3s).
 \tag{5}
$$

Its diffusion coefficient is one. Its drift before adding the scalar killing term is $-\Gamma\nabla V$. This drift can also be specified by local symmetric proposals in arclength and acceptance ratio $\min(1,e^{-\Gamma\Delta V})$. Detailed balance fixes the weight. The continuum rule (5) is the model analyzed here. Absorbing $w_\Gamma^{1/2}$ into the wavefunction changes its kinetic part in flat measure to

$$
 \sum_i(\partial_i+\Gamma V_i/2)^*(\partial_i+\Gamma V_i/2)
 =-\Delta+\Gamma^2|\nabla V|^2/4-\Gamma\,\Delta V/2
$$

with the transformed boundary condition. The second term alone would miss the last one. The cancellation of transverse ground energy is built into this detailed-balance choice. There is no claim that the old laboratory oscillator supplies the drift.

### The remaining coordinate and its measure

The Jacobian of $(b,u,v)\mapsto(s_A,s_B,s_C)$ and the metric length along the minimum curve are

$$
 J=\frac{2b^2}{(1-b^2)\sqrt{uv}(b^2-u)(b^2-v)},\qquad
 \ell'(b)^2=\frac4{(1-b^2)^2}+\frac4{(b^2-1/2)^2}.
$$

Write $J_0=J(b,1/2,1/2)$. The limiting scalar form in $L^2(J_0\,db)$ is

$$
 \int J_0\left(\frac{|F'(b)|^2}{\ell'(b)^2}
          +S_\lambda(b,1/2,1/2)|F|^2\right) db .
 \tag{6}
$$

The measure includes a transverse volume factor. It differs from bare arclength. Its independence of bend is what allows it to drop out of the normalized link law. The coefficient along arclength remains one.

**Proof.** Normalize the two transverse Gaussian factors to probability and retain $J$ in the scalar product. Both $J$ and the metric are uniformly bounded above and below. For one centered coordinate $y=u-1/2$ the weighted Neumann operator is $-d^2/dy^2+2\Gamma y\,d/dy$. Its nonzero eigenvalues are the Dirichlet eigenvalues of the same expression plus $2\Gamma$. Differentiate the eigenvalue equation to see one direction. Integrate the Dirichlet eigenfunction and choose the additive constant to see the converse. Dirichlet eigenvalues bound Neumann eigenvalues with the same zero-based index from below. Induction therefore gives the $j$th Neumann eigenvalue at least $2j\Gamma$.

For vectors of bounded form energy the Gaussian product variance estimate now makes the transverse deviation from the mean $O(\Gamma^{-1/2})$ in norm. The means have bounded ordinary $H^1_0$ norm in $b$. Compactness gives strong convergence to a function of $b$ alone. For the lower bound on derivatives, at fixed $b$-derivative minimize the positive metric form pointwise over both transverse derivatives. The Schur complement of the inverse metric gives the reciprocal squared length of the tangent at fixed $u,v$. Averaging this bound by Cauchy–Schwarz gives the coefficient $1/\mathbb E[\ell'(b,u,v)^2/J(b,u,v)]$ for the derivative of the Gaussian mean, where the length is taken along fixed $u,v$. It converges uniformly to $J_0/\ell'(b)^2$. Norms and scalar terms converge by concentration and boundedness. For an upper bound take smooth compactly supported $F(b)$ with a linear transverse correction $\sum_i y_i c_i(b)$ whose two slopes minimize the metric at the center. Its norm correction vanishes and its energy approaches (6). Approximate general Dirichlet functions by density. Min-max on finite spans and compactness of bounded-energy sequences give convergence of each fixed eigenvalue. The product comparison below controls the trace tails.

In particular, the first two limiting levels are distinct and finite. There is no diverging selection energy along the curve. At $\lambda=\pi/3$ the first gap from (6) is about **3.80234**.

### Numerical confinement test

The three-variable calculation uses Legendre functions vanishing at both $b$ ends, Hermite polynomials in $\sqrt\Gamma(u-1/2)$ and $\sqrt\Gamma(v-1/2)$, and product quadrature including the Jacobian. It retains cross terms in the kinetic metric. The table uses 48 longitudinal functions, four functions per transverse coordinate and 100 quadrature points per coordinate. Gaussian tails beyond nine in the scaled variable are dropped. The width is the ground-state root mean square deviation of either squared product from $1/2$.

| $\Gamma$ | Width | Ground energy | First gap |
|---:|---:|---:|---:|
| $10^4$ | 0.007069 | 11.67636 | 4.16683 |
| $10^5$ | 0.002236 | 11.62656 | 3.91771 |
| $10^6$ | 0.000707 | 11.61256 | 3.83976 |
| $10^7$ | 0.000224 | 11.60859 | 3.81678 |
| Reduced form (6) | 0 | 11.60611 | 3.80234 |

At the largest strength, using 32 longitudinal functions and three transverse functions per direction gives 3.82223. At 48 and three the value is 3.81682. The basis comparisons expose the numerical uncertainty. The final difference from (6) includes finite-strength and truncation effects.

## 5 · Does the soft rule preserve the full oscillator calculation?

**Sufficient rate.** Keep the fixed spatial graph, pinned cells, independent coordinate weights, balanced hopping, frame-following derivative and temporal rings of [the previous calculation](COLLECTIVE_SHAPE_MOTION.md). Give each spacetime cell (5), shared by faces incident to that link. No angular kinetic energy acts on the bend labels. Let $L=32N$, $\delta=(10/13)^{2N}$, $x=2g^2\delta^4$, $g>0$. A sufficient condition for the same normalized Euclidean limit on a fixed time interval is

$$
 \frac{L^2}{\Gamma x^2}\longrightarrow0.
 \tag{7}
$$

For instance $\Gamma=L^3/x^2$ works. This is a deliberately conservative upper requirement for the proof. No matching necessity, optimal rate or fixed-strength success is claimed. At $g=0.83,N=9$ the example strength is of order $10^{23}$ in the chosen units. This is a serious cost.

### Scalar estimates used in the comparison

Let $G$ denote one cell (5), with either (3) or its center value at fixed $b$. Both potentials are nonnegative and uniformly bounded on the box for all bends. Let $\langle\cdot\rangle_G$ denote the normalized Gibbs expectation at inverse temperature one. The kinetic form and norm compare uniformly with the flat Dirichlet interval times the two one-dimensional weighted Neumann forms above. Min-max therefore bounds the heat sum at any fixed positive temperature by a constant times the product of the three comparison sums (with a fixed rescaling of time). The trial function depending on $b$ alone gives a bounded lowest eigenvalue. Thus the partition function is bounded above and below and every thermal energy moment is bounded uniformly for $\Gamma\ge1$.

For either centered coordinate $y$, uniformly in the bend, we need

$$
 \langle|y|^j\rangle_G\le C_j\Gamma^{-j/2},
 \qquad |\langle y\rangle_G|\le C/\Gamma .
 \tag{8}
$$

Here the second bound uses the **signed** first moment. For a normalized eigenvector $\psi$ with energy $E$, put $M_k=\int y^{2k}|\psi|^2\,d\mu$ in the weighted volume of (5). Integration by parts against the Gaussian derivative with $y^{2k-1}|\psi|^2 J$ has favorable boundary sign on both sides. The logarithmic derivative of $J$ is bounded. Cauchy–Schwarz and absorption yield, for large $\Gamma$,

$$
 \Gamma M_k\le C_k\left(M_{k-1}+
  \Gamma^{-1}\int y^{2k-2}|\nabla_s\psi|^2\,d\mu\right).
$$

For $k=1$ the last integral is at most $E$. For $k\ge2$, test the eigenvalue equation with $y^{2k-2}\psi$. Absorbing its cross term bounds the integral by $C_k(E M_{k-1}+M_{k-2})$. Induction gives $M_k\le C_k(1+E)^k\Gamma^{-k}$. Thermal summation and interpolation give the absolute moments. For the signed mean use a smooth cutoff equal to one around zero and supported away from the two normal faces. Integrating the Gaussian derivative against the cutoff times $J|\psi|^2$ costs at most $C(1+\sqrt E)/\Gamma$ and the omitted part is bounded using $M_1$. This proves (8).

It follows by Taylor expansion that any smooth bounded local scalar with two bounded derivatives differs in mean from its center value by $O(1/\Gamma)$ **at fixed center function of $b$**, meaning that the expected difference is taken in the same Gibbs state. The signed-mean argument allows a smooth bounded coefficient depending on $b$ by retaining it under the transverse derivative. Comparing the two scalar Gibbs states by the variational inequality in both directions gives

$$
 Z_{G,\lambda}=Z_{\rm base,\Gamma}\,|1-k e^{i\lambda}|^{-6}
                  \exp[O(1/\Gamma)],\qquad k=1/\sqrt2 .
$$

The common base uses the center scalar potential with its constant angular part removed. This is the old bend density to the indicated accuracy. The proof never replaces the reversible volume with unweighted arclength.

### Ring comparison with noncommuting geometry

At fixed angles let $F_0$ be the direct sum of reference ring Hamiltonians in the sense of adding independent many-body energies. Let $F(y)$ use the actual edge phases. Their local changes $d_i$ are smooth, $|d_i|\le C|y_i|$ and $\langle d_i\rangle=O(1/\Gamma)$, $\langle d_i^2\rangle=O(1/\Gamma)$ by (8). With the radial derivative all connection components vanish in the chosen moving coordinates. The shape kinetic operator still fails to commute with these hopping phases.

On a strip with $m$ time layers there are $O(m)$ faces and $O(mL)$ cells, with incidence bounded at fixed spatial graph. Use the [Gibbs variational and Golden–Thompson inequalities](https://arxiv.org/pdf/1109.5889#page=5). The latter applies sector by sector at fixed occupation, then by positive summation. The lower trial state is the product of the exact scalar Gibbs states and the reference full oscillator Gibbs states.

* **Lower comparison.** In the reference thermal state, each local mean occupation per hand is $O(L/x)$ uniformly in total twist, from the [diagonal resolvent calculation](MOVING_MARKER_QUANTA.md). Cauchy–Schwarz gives the same bound on the magnitude of a two-site hopping expectation. Taking the mean of the phase change first gives $|\langle e^{id_i}-1\rangle|\le C/\Gamma$. There are $O(L)$ hops per ring. The product-state excess energy is at most $C m L^2/(\Gamma x)$, which bounds the negative log ratio from above.
* **Upper comparison.** Golden–Thompson bounds the ratio by the scalar heat-diagonal expectation of the product of frozen ring trace ratios $Y_f=Z_F(\theta_f+\Delta_f)/Z_F(\theta_f)$. Here $\Delta_f$ is a signed sum of local changes along that face. The scalar heat diagonals are independent between cells. Ramifications of sharing a cell are handled below.

By the [uniform thermal determinant estimate](SHAPE_OSCILLATOR_EXCHANGE.md), $Y_f$ is within a factor $\exp[O(Le^{-L})]$ of
$$
 \frac{[xg^2+2r(1-\cos\theta_f)]^2}
 {[xg^2+2r(1-\cos(\theta_f+\Delta_f))]^2},
 \qquad r=1-g\sqrt x.
$$
For the leading ratio raised to any fixed integer $h$, the value is one at zero displacement. Its first derivative there is $O_h(x^{-1/2})$ and the second derivative at displacement $z$ is bounded by $C_h x^{-1}(1+|z|/\sqrt{x})^{4h}$. Indeed the denominator before squaring is a positive constant plus the square of a chord. Its logarithmic derivatives are bounded by $C/\sqrt{x}$ and $C/x$. The chord length is Lipschitz. By (8), $|\mathbb E\Delta_f|\le C L/\Gamma$ and $\mathbb E|\Delta_f|^j\le C_j(L/\sqrt\Gamma)^j$. Taylor's formula therefore yields
$$
 \mathbb E Y_f^h\le\exp\{C_h[L^2/(\Gamma x)+Le^{-L}]\},
$$
once $L/\sqrt{\Gamma x}\le1$.

Color the faces using a fixed number $h$ of colors so faces of one color never share a link, for example by a greedy coloring of the bounded-degree incidence graph. Apply Hölder across colors and independence within a color. This gives a bound on the entire upper log ratio of $C m[L^2/(\Gamma x)+Le^{-L}]$. The scalar denominator correction is $O(mL/\Gamma)$ and is absorbed. These comparisons are uniform in all the bend labels. They also apply to independently traced layers, using the same scalar cost counting as the reference.

After removing common scalar normalizations, integrate the positive weights against the same bend measures. On bounded elapsed time $m=O(1/x)$, the relative error goes to zero by (7). For kernel matrix elements, domination by the reference positive integral kernel applied to absolute boundary vectors gives the corresponding operator control since the reference powers are uniformly bounded. Here the observable boundary variables are the calibrated link angles of the previous model, defined by the center products and bend labels. The soft geometry is traced internally. A detector that reads fluctuating instantaneous boundary products would need a separate comparison.

Under these choices the effective Hamiltonian on divergence-free fluxes remains

$$
 aH=\frac{g^2}{2}\sum_e n_e^2+\frac1{g^2}\sum_p(1-\cos\Theta_p)
$$

in the time limit on that fixed graph. The [compact Abelian lattice interpretation](https://arxiv.org/abs/1806.08797) is unchanged. The result does not derive the time calibration or a continuum limit in space.

### Small coupled diagnostic

The script also diagonalizes a four-site ring with one circular quantum, $J=0.45$ and the **actual two moving phases** at $\lambda=\pi/3$. Its comparison holds the phases fixed on exactly the same scalar background. The larger calculation has 432 states including all three radial coordinates. At zero applied twist the log of the trace ratio is $-2.49\,10^{-6}$, $-2.50\,10^{-7}$ and $-2.50\,10^{-8}$ at $\Gamma=10^4,10^5,10^6$. At the last strength with twist 0.9 it is $-2.52\,10^{-8}$. This tests the dependence on the restoring strength in a small sector. It cannot certify (7) or the full occupation trace.

## 6 · Reverse direction, reconstruct an unmarked chain from one square

For one physical square the limiting operator on integer fluxes has the form

$$
 H_{nn}=2g^2 n^2+\beta,\qquad H_{n,n\pm1}=-\beta/2,\qquad\beta>0
$$

in dimensionless units. More generally take any real diagonal bounded from below and strictly negative bounded nearest off-diagonals on a line. The observer has distinguishable states, without their integer labels, and a **matrix** of normalized Euclidean responses at one positive time $T$,

$$
 K=e^{-TH},\qquad S_{ij}=K_{ij}/\sqrt{K_{ii}K_{jj}} .
 \tag{9}
$$

Equivalently $S$ is the Gram matrix of normalized states obtained by evolving the individual inputs for half the time. A preparation that gives these normalized states suffices. From raw data the diagonal normalization must happen before the independent row distortions. A single global partition function or the unordered list of eigenvalues does not give this matrix.

### The ordering inequality

For $i<j<k$,

$$
 0<S_{ik}<S_{ij}S_{jk},\qquad 0<S_{ij}\le1 .
 \tag{10}
$$

Here is a direct argument. The strictly positive kernel follows by the expansion in nearest-neighbor jumps between diagonal heat factors. Cauchy–Schwarz gives the upper bound. For the strict inequality take the antisymmetric square of the two independent evolutions. In the basis indexed by ordered pairs $a<b$ its generator moves one endpoint one step at a time with positive rate, and discards collisions. There is no sign from exchanging endpoints because a nearest step cannot cross the other endpoint without landing on it. The entry from $(i,j)$ to $(j,k)$ is positive. Move the right particle first and then the left. Its value by exterior multiplication is exactly
$K_{ij}K_{jk}-K_{ik}K_{jj}$. Division by positive factors gives (10). Bounded jumps and diagonal energies bounded from below justify the convergent time-ordered expansion on the infinite line. This is the nonintersection mechanism of [Karlin and McGregor](https://msp.org/pjm/1959/9-4/pjm-v9-n4-p13-s.pdf) applied here with diagonal weights.

### An ordinal test without equal scores on both sides

Record a distinct pair $i,k$ as an edge unless there is a third state $j$ with both

$$
 S_{ij}\ge S_{ik},\qquad S_{kj}\ge S_{ki}.
 \tag{11}
$$

Only comparisons inside the same row are used. Independent strictly increasing changes of scale per row preserve the rule. Any intermediate vertex satisfies both inequalities strictly by (10). An outsider on either side fails one of them. Therefore the recovered edges are exactly consecutive states. This also works on a finite consecutive box. There is no need to identify a preferred direction or to assume that the best scores on the two sides are tied.

For an infinite line, the [Lean bridge](experiments/clock_flux/ClockFlux.lean) proves the rule from the displayed order hypotheses, applies the imported chain theorem to it and transports the prime-power depth formula. Under the button chart the recovered graph equals the [one-meeting graph](https://github.com/tomdif/the-clock-with-one-button/blob/0ac3adf5f1bb952a19a4790bdd6ec1412d6c038b/chain/Chain.lean#L1431). For any distinct labels $a,b$ the last matching level at a prime $p$ is $\nu_p(|b-a|)$. The labels are proof coordinates. The theorem does not attach an absolute flux zero or a sign to an unmarked point. The arithmetic supplement can then use that depth to predict the location of its own peak when its marks and aligned channels are supplied. Nothing here identifies the numerical value of an incidence interval with a thermal amplitude.

### When the line breaks

* With hopping only by $\pm q$ the matrix is block diagonal by residue class modulo $q$. On each component (10) holds in its own order. Across components both scores are zero, and a third state in either component witnesses (11) using a weak inequality. Thus for infinite components one obtains $q$ lines. A single observed component can be relabeled to look like a unit line. An independent unit reference or a complete inventory is needed to detect the loss.
* A purely electric diagonal matrix gives no edges by the weak rule with at least three states. A strict-intermediary rule instead reports every pair there. Exact zero ties matter.
* Removing the zero-flux state from the observed unit line makes $-1,+1$ false neighbors. Independent point permutations in different rows also invalidate the common comparison. One global permutation is harmless.
* The script applies the test to 13-state windows at four times with step sizes 1, 2 and 3. All 288 randomized aligned relabelings and row rescalings recovered the intended graph. At $T=0.5$ using raw $K$ on the unit line lost six true edges and added six spurious ones. An arbitrary change of scale **before** normalization is outside the guarantee.

### A second, finite-step warning from the original half-turn control

Consider a different measurement. Take one step between balanced states of $R=K_N^{1/2}D_sK_N^{1/2}$ in the [previous transfer convention](COLLECTIVE_SHAPE_MOTION.md). Normalizing its diagonal leaves $b_{m-n}^4$ on the square, since a balanced change uses four identical link increments. With independent flip probability $p_\pi$ per completed link and visibility $v_\pi=1-2p_\pi\ge0$, the first two scores become

$$
 [v_\pi(10/13)^{2N}]^4,\qquad [(4/13)^{2N}]^4.
$$

All larger steps have strictly smaller scores than the second by the exact coefficients and tail bound in the previous study. When $v_\pi<(2/5)^{2N}$ the **top-tie** rule reports two-step neighbors even with some nonzero one-step response. At equality both sets survive. Above it the one-step neighbors win. For $N=2$ the switch is at visibility 0.0256. A finite-step top comparison and the positive-time order theorem are different tests. Equation (10) was proved for an actual nearest-neighbor generator.

## 7 · From the 72-step demonstration to a finite noise bound

A pressure test of (11) on all fluxes from $-36$ through $36$ recovered 72 edges after scrambling. The worst absolute comparison margin of that rule in the numerical sample is only about $4\,10^{-158}$. The near-zero entries are a serious numerical weakness. The following local alternative has an explicit larger guarantee.

On a consecutive finite box of at least four states take the two strongest **distinct other states** in each row, breaking any tie at the cutoff arbitrarily. Keep an edge only if both ends selected each other. Let $J=\beta/2$ and let $D$ be the diagonal range of $H$ on the box. At distance exactly $j$ there is a shortest path. At distance at least $j$ all paths have at least $j$ jumps. The jump expansion and the diagonal normalization give bounds

$$
 L_j=e^{-(D+2J)T}\frac{(JT)^j}{j!}\le S_{\text{distance }j},
 \qquad
 S_{\text{distance }\ge j}\le U_j=e^{(D+2J)T}\frac{(2JT)^j}{j!}.
$$

For the upper bound there are at most $2^l$ paths of length $l$ and the exponential tail is at most $e^{2JT}(2JT)^j/j!$. Diagonals are at least $e^{-T\max H_{ii}}$ and at most $e^{-T\min H_{ii}+2JT}$. This proves the estimates including the effect of normalization.

Independent additive errors of magnitude at most $\varepsilon$ in the normalized scores are allowed before unknown strictly increasing row transformations, provided

$$
 2\varepsilon<\min(L_1-U_2,\ L_2-U_3).
 \tag{12}
$$

Each interior state selects its immediate neighbors. Each endpoint selects its neighbor and the state two steps away. The second choice is never reciprocal at the endpoint, so the mutual edges recover precisely the path. The second bound is essential to this proof. If the two spare endpoint slots select one another, they close the path into a cycle. The script induces that error by setting the two corner scores to $10^{-6}$, well below the first margin alone.

At $g=0.83,\beta=1/g^2,T=0.0005$ the 73-state bound allows $\varepsilon<1.33946\,10^{-8}$. The 64 randomized noise cases and one adversarial near/far perturbation passed at $1.31267\,10^{-8}$. The measured endpoint distance was 72. Its last matches are at levels 3 and 2 for primes 2 and 3. This is finite path reconstruction followed by ordinary factorization. A finite path's own symmetry group does not give the infinite translation-ring theorem.

## 8 · Reproduction and scope

Run the [Python checks](scripts/primitive_clock_dynamics.py) from UnifiedTheory with normal assertions. To check the separately versioned [bridge](experiments/clock_flux/ClockFlux.lean), pass a built copy of the pinned Clock repository to the helper.

```sh
python3 -B -W error scripts/primitive_clock_dynamics.py
bash experiments/clock_flux/check.sh /path/to/the-clock-with-one-button
```

| Lean source | Checks | Formal content |
|---|---:|---|
| [PrimitiveClock](UnifiedTheory/Audit/PrimitiveClock.lean) | [12](scripts/CheckPrimitiveClock.lean) | Primitive optimum, raw contraction algebra, reciprocal motion and wrong-step optimum |
| [SoftCoordination](UnifiedTheory/Audit/SoftCoordination.lean) | [12](scripts/CheckSoftCoordination.lean) | Normal eigenvalue polynomial, raw locking, scalar moment and scale implications |
| [FluxRankWindow](UnifiedTheory/Audit/FluxRankWindow.lean) | [5](scripts/CheckFluxRankWindow.lean) | Two choices, endpoint exception, mutual edges and noisy separation |
| [ClockFlux](experiments/clock_flux/ClockFlux.lean) | 8 | Ordering-to-chain theorem, monotone invariance, exact button-graph identification, arithmetic and depth via the Clock import |

The first 29 declarations were checked with Lean 4.28.0 in UnifiedTheory. The eight bridge declarations were checked against the Clock project with Lean 4.34.1. All 37 new declarations used only standard Lean axioms. The two toolchains are deliberately separate. The heat minors, Fourier response, soft and hard confinement, operator bounds and spectral limits remain written derivations. No upstream proof counts were added. The original film and its expanded repository were left untouched.

**Remaining physical question.** A local unit-winding preference produces the correct reciprocal products. Detailed balance around that preference protects the mobile direction in the stated limit. The original scalar cost alone favors collapse. A physical completion must generate the normalized response, the preference and the rate of restoration, or exhibit a different mechanism that passes the same tests. The calibrated time relation, balanced exchange, oscillator frame transport, spatial graph, supplied probe and static angular labels are still inputs. No experimental evidence, gravitational completion or derivation of the observed electromagnetic coupling follows from the chain reconstruction.
