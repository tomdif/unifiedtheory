# The full integer difference of two Wilson threshold counts

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Diagonal reflection](WILSON_ORIENTATION_CURVATURE.md) · [Count modulo an integer](WILSON_EXPONENTIAL_TESTS.md) · [Finite checks](scripts/wilson_orientation_counts.py) · [Record](data/wilson_orientation_counts.json)

The difference of two threshold counts on different face orientations can be used without any modulus or coarse rounding. This includes any threshold on that difference, and any function of the integer whose values remain uniformly bounded. The extra input is a bounded ratio for unmarked rectangles. We do not use a pointwise upper bound on the Wilson action variance.

## 1. Observation and hypotheses

Use ordinary periodic $SU(2)$ four-cubes with $4\mid n$, $b\to\infty$, $b^2/n\to0$ and the ordinary and diagonal transfers and bounded $H$ of [Orientation curvature §1](WILSON_ORIENTATION_CURVATURE.md#1-exact-setting). In particular these are the fixed physical side assumptions with the stated one-reference pressure bound. For distinct spatial axes $i,j,k$ and a common threshold $t\in[t_-,t_+]\subset(0,\infty)$ set
$$
 \begin{aligned}
 B_{\alpha}(x)&=\mathbf1_{\{b(1-W_{\alpha}(x))\le t\}},\\
 D(x)&=B_{ik}(x)-B_{jk}(x),\\
 F(x)&=B_{ik}(x)+B_{ik}(x+e_j)-B_{jk}(x)-B_{jk}(x+e_i).
 \end{aligned}
$$
Each $F$ compares the two opposite $ik$ faces of a spatial unit cube to its two opposite $jk$ faces. Let $S$ be **any** deterministic set of $m$ cube bases, with overlaps of faces allowed. Write
$$
             N_S=\sum_{x\in S}F(x).
$$
If $\mathcal E$ records links separated from the used faces by a minimum vertex distance tending to infinity in lattice ticks, then
$$
      \boxed{\displaystyle
          \mathbb E\|\mathcal L(N_S\mid\mathcal E)
                          -\mathcal L(N_S)\|_{\rm TV}\to0.}        \tag{1}
$$
The variation norm uses tests of modulus at most one. Both the threshold and sets may change with $n$. For complete spatial cuts $N_S$ equals twice the difference of the two actual counts, so this reads the difference exactly. In contrast with the [modular estimate](WILSON_EXPONENTIAL_TESTS.md#1-results), no restriction to a range below the square root of the number of inputs is needed.

For a slab of width $r$ with $n-2r\to\infty$, a centered uniformly bounded function $G$ of this integer satisfies $\nu_G(E\le\theta_n)\to0$ for every $\theta_n\downarrow0$ in tick units. Indeed put a reflected copy at gap $l_n\to\infty$ with $2l_n\le n-2r$, $l_n\theta_n\le1$, and use (1) and [the positive heat pairing](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference). This is an absolute bound. It is a fraction bound if the ordinary variance stays bounded below. The [stationary conclusion](WILSON_RARE_BAND.md#2-the-stationary-variance-and-arbitrary-amplitudes) for arbitrary square-integrable functions applies on thin slabs given the trace bounds there.

## 2. Comparing threshold covariances with Gaussian ones

Use either the ordinary quotient $\Lambda_0$ or the tilted quotient $\Lambda_1$ for $i,j$ from [the local calculation](WILSON_LOCAL_GAUSSIAN.md#1-hypotheses-and-conclusion). Normalize each by its own partition. We may pass to a subsequence $t\to t_0$ in the indicated interval. On either geometry the law in each fixed window of transported curvatures converges to the three-color infinite-lattice Gaussian curl field. Two windows at diverging quotient distance have independent limits. Indeed the [direct mean bound](WILSON_MEAN_DIRECT.md) supplies the required mean on any fixed real neighborhood of $b$, since $n\ge2b$ eventually. The partition comparison supplies $1\le Z_1/Z_0\le H$. The threshold limit has probability zero of equality because the one-face Gaussian has covariance $\tfrac12 I_3$. Thus these statements apply to the bits as well.

For the finite curl projection $P$, take three independent standard Gaussian face arrays $\xi_c$ and put $g_c=P\xi_c$. Write $B_f^G=\mathbf1_{\{|g_f|^2/2\le t\}}$. Let $C$ and $C^G$ be the covariance matrices of the actual and Gaussian bits. We will prove, in operator order on both geometries,
$$
                         C-C^G\succeq-o(1)I.                      \tag{2}
$$

### A Gaussian projection estimate for indicators

Write $p_f=P_{ff}$. Uniformly in the finite set of face types $p_f\to1/2$, by the projection multiplier and its Riemann sums. For the packing projection $Q\le P$ of [Dirichlet variance](WILSON_DIRICHLET_VARIANCE.md#2-boxes-and-the-boundary-condition) put $z_c=Q\xi_c$ and
$$
       R_f=\mathbb E[B_f^G-\mathbb E B_f^G\mid (z_c)_{c=1}^3].
$$
This is a centered bounded function of $z_f$ alone, zero outside the variable faces. Denote its covariance by $C^Q$. Then $C^G-C^Q$ is positive semidefinite. The two covariance entries at $f,h$ have the same formula $\Psi(a)$ evaluated respectively at
$$
          a=P_{fh}/\sqrt{p_f p_h},\qquad a'=Q_{fh}/\sqrt{p_f p_h}.
$$
Here $\Psi$ is the covariance of the indicators for two standard three-vectors with cross covariance $a I_3$ and radii $\sqrt{2t/p_f},\sqrt{2t/p_h}$. For the conditional means use independent residual copies on $P-Q$ in the two slots. This works even at $f=h$.

Uniformly over these radii $\Psi$ is continuous on $[-1,1]$ with a common modulus. Use the representation $U,aU+\sqrt{1-a^2}V$ with independent standard normals and compactness of the radii, including $a=\pm1$. It is even and vanishes at zero. On $|a|\le1/2$ the first two derivatives are uniformly bounded by differentiation of the joint Gaussian density on the bounded balls. Consequently $|\Psi(a)|\le C |a|^2$ on the entire interval. In particular $C^G$ has a uniformly small absolute row tail outside large quotient balls, by [the deterministic projection moment (9)](WILSON_QUANTITATIVE_COVARIANCE.md#3-comparing-fourier-modes-away-from-the-corners). Its fixed-offset limits on the two geometries coincide.

For a fixed row $f$ put $u_f=\sqrt{(P-Q)_{ff}}$. We have $\sum_h |a-a'|^2\le C u_f^2$ and $\sum_h (|a|^2+|a'|^2)\le C$ by the projection identities. On entries with both absolute correlations at most $1/2$, the row sum of the absolute differences of the covariances is at most $Cu_f$ by the derivative bound $|\Psi'(a)|\le C|a|$ and Cauchy–Schwarz. Only a bounded number of entries remain, and each costs at most the common continuity modulus at $C u_f$. Averaging over packing translations gives $\mathbb E_{\rm tr} u_f^2\le C(1/L+L/n)$ by the rank loss. The resulting row sums tend uniformly to zero, first taking $n\to\infty$ at fixed box length $L$, then $L\to\infty$. The same bound holds on column sums. Thus
$$
           \lim_{L\to\infty}\limsup_n
                  \|C^G-\mathbb E_{\rm tr}C^Q\|_{\rm op}=0 .      \tag{3}
$$

### Coupling to the projection in each fixed box

Fix $L$ first, a translation and a real coefficient vector $w$ on individual faces. Use the centered sums $Y=w\cdot(B-\mathbb E B)$ and $R=w\cdot(R_f)_f$. Retain only boxes with a used variable face and freeze the other links. We can sample the actual field and $z$ together so $z$ has its standard product law on the three Dirichlet ranges independently of the frozen links and
$$
          \mathbb E R^2=w^\mathsf T C^Q w,\qquad
          \mathbb E YR=w^\mathsf T C^Q w+o_{n\to\infty;L}(1)\|w\|^2. \tag{4}
$$

To verify the second identity, apply the [conditional chart construction](WILSON_QUANTITATIVE_COVARIANCE.md#2-an-independent-gaussian-part-in-each-box) at fixed $L$ with small-action bound $M^2$ in place of $L^5$, radius $4M$ for the chart and $2M$ for the sampled Gaussian. Here $M$ is first fixed large. A small-action extension gives $\|r_\perp\|\le2M$ for large $b$, and all scaled logs in the chart are bounded in terms of $L,M$. The uniform chart errors are $o(1)$ at fixed $L,M$ by Taylor expansion. By the bounded mean per face the actual omitted mass is $O_L(M^{-2})$ before conditioning. The Gaussian tail tends to zero with $M$. Choosing $M\to\infty$ sufficiently slowly therefore gives mean failure probability $o(1)$ per box and on success
$$
                \sqrt b\,\operatorname{Im} U_f=(z+r_\perp)_f+o(1)
$$
in the combined tree frame, for the finite list of faces. The tree paths provide the required fixed transports in the local limit. In particular the projection of the actual scaled imaginary array onto the Dirichlet range differs from $z$ by $o(1)$ in probability. It follows that the joint limit of the actual local array and $z$ is a Gaussian curl array and its projection onto that range. The finite Gaussian array and $z$ have exactly the same joint limit since $QP=Q$ and the entries of $P$ converge locally.

The formula for $R_f$ integrates a Gaussian of covariance $(p_f-Q_{ff})I_3$ centered at $z_f$. As $n$ increases this residual variance has a limit. If it is zero in the limit, possible discontinuity occurs only on the limiting sphere, a null event because then $Q_{ff}=1/2$. Otherwise the function is continuous in the parameters and argument. Thus each mixed entry in a fixed box equals its Gaussian counterpart up to $o(1)$ by bounded convergence in law. Each box has a fixed number of entries depending on $L$. Cross terms between boxes vanish because the pairs are conditionally independent and each $R_f$ has conditional mean zero. Terms of the actual sum on frozen faces also vanish against $R$. This proves (4) by summing the squared coefficient bounds over boxes.

Nonnegativity of $\mathbb E|Y-R|^2$, translation averaging and (3) give (2). In addition, whenever $\|w\|$ stays bounded and $w^\mathsf T(C-C^G)w\to0$, we obtain
$$
 \mathbb E W_2^2\big(\mathcal L(Y\mid\mathcal E),
                       \mathcal L(w\cdot(B^G-\mathbb E B^G))\big)\longrightarrow0. \tag{5}
$$
Choose a translation with projection loss no larger than its average. Add the independent residual Gaussian on $P-Q$. The squared error from $R$ to the full centered Gaussian statistic is exactly the projection loss. Equations (3)–(4) give the result by the squared triangle inequality. The exterior remains frozen for large $n$ at each fixed $L$. One can include additional fixed-size records adjacent to the sources if the squared coefficient mass within any fixed distance of those records tends to zero. Simply drop all boxes meeting those records. At fixed $L$ the additional loss is $o(1)$ by bounded box size and the stated mass condition.

## 3. Exact variance comparison for this contrast

Let $C_F,C_F^G$ be the translation-invariant covariances of the four-term mark $F$ on the ordinary cube, and similarly on the tilted quotient when specified. We claim on the ordinary cube that
$$
                       \|C_F-C_F^G\|_{\rm op}\to0 .               \tag{6}
$$
The lower bound on both quotients follows from (2) since the four-term map and its adjoint have norm at most four. The Gaussian covariances have uniformly small absolute tails outside large balls by §2.

For $v=e_a$ or $v=e_i+e_j$, with $\Delta_{2v}$ the difference of step $2v$, on either quotient we have
$$
                \sum_x |\Delta_{2v}^{32}(C_F-C_F^G)(x)|\to0.       \tag{7}
$$
Indeed [the two-clock difference estimate](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) applies to these bounded marks. They can be inserted as functions of links in a block with fixed padding, even in a diagonal clock, by keeping any split walls in its interior. At large $s(x)=\max_a\operatorname{dist}(x_a,(n/2)\mathbb Z)$ this gives the absolute bound $C H (1+s(x))^{-8}$ on the actual differences. There are at most sixteen neighborhoods in a fundamental quotient, giving a uniformly summable tail in $s$. The Gaussian tail obeys the same required tightness by §2. In a bounded neighborhood of an actual period the entrywise limits match. In a bounded neighborhood of any other half-period both entries vanish in the limit by the independent-windows assertion in §2 and Gaussian projection decay. This proves (7).

On both geometries set $N=n/2$ and
$$
       Z_m=n^{-3/2}\sum_{x_i+x_j=2m\bmod n} F(x),\qquad
       h_l(m)=\mathbb E_l Z_0 Z_m,\qquad m\in\mathbb Z/N
$$
with $l=0,1$ the geometry and $g_l(m)$ the Gaussian counterpart. These sums are centered by exchange of $i,j$. Reflection through diagonal height one exchanges the two face types and the two offsets in the mark, changing its sign. The four faces fit in a single diagonal strip of height two. Each uses just one of $i,j$, so there is no split face straddling a wall. The [skew-adjoint row argument](WILSON_ORIENTATION_CURVATURE.md#3-comparing-the-shifted-and-unshifted-diagonal-clocks) gives
$$
                   |h_0(m)|\le H[-h_1(m)]\quad(m\ne0).             \tag{8}
$$
On a full even-layer sum every $ik$ face is counted once because the displacement by $e_j$ flips parity, and likewise every $jk$ face once. Thus with unnormalized Fourier sums,
$$
          \widehat h_l(0)=\frac{2}{n^4}\operatorname{Var}_l\sum_x D(x),
          \qquad
          \widehat C_{F,l}(0)=2\widehat h_l(0).                    \tag{9}
$$
The second equality uses $\sum F=2\sum D$. Both identities hold for the Gaussian comparison. By (2), $\widehat h_1(0)\ge\widehat g_1(0)-o(1)$.

Take a sequence of common clock angles converging to $u\in(0,\pi)$. Moving by $2(e_i+e_j)$ advances $m$ by two. Summing (7) over layers and dividing by the absolute difference multiplier, bounded away from zero, gives $\widehat h_l(u_n)-\widehat g_l(u_n)\to0$ for $l=0,1$. The Fourier sums are real by exchanging slots. Multiply (8) by $1-\cos(m u_n)$ and sum to bound
$$
        \widehat h_0(0)-\widehat h_0(u_n)
                      \le H(\widehat h_1(u_n)-\widehat h_1(0)).
$$
For the Gaussian layer sums the changes from zero tend uniformly to zero as $u\downarrow0$ after $n\to\infty$. Indeed the layer distance to zero modulo $N$ is bounded by the quotient distance to the origin, and the kernels have uniformly small absolute tails. This proves the upper bound in (6) at zero by (9).

Finally the ordinary Fourier variance of $F$ is nonincreasing in the absolute angle of each coordinate separately on $[0,\pi]$. In time the mark is on a cut. In any spatial axis it is a real one-step insertion even under reversal of that strip, including when some marked faces are on its static boundaries. Hence the contact-independent [geometric sum formula (10)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes) applies also to each transverse Fourier sum, with adjoints given by complex conjugation. Its terms rise with the cosine, and equal-eigenvalue terms can only increase the zero mode. At characters tending to a point with some angle outside $\{0,\pi\}$ modulo $2\pi$, (7) compares the two Fourier variances directly. At the origin use the upper bound at zero. At any other corner lower one absolute angle approaching $\pi$ to the nearest grid angle below $\pi-\delta$, use (7) there, then send $\delta\downarrow0$. The Gaussian Fourier sums are equicontinuous on the character grids by their uniform tails. The resulting upper bounds and (2) prove (6) by the subsequence criterion.

## 4. Recovering the exact lattice of possible counts

Every face in $N_S$ has a coefficient of absolute value one or two when used, positive for $ik$ and negative for $jk$. The sum of the absolute values is $4m$. Thus there are at least $2m$ distinct used faces. For $m\to\infty$, (6) supplies the equality needed for (5) with $Y=N_S/\sqrt m$. Indeed the coefficient vector on bases has norm one and its image on faces has norm at most four. The sum is centered by exchange symmetry of the orientation means. Mixing the conditional couplings in (5) also compares the marginal with the same fixed law. By the triangle inequality and $W_1\le W_2$,
$$
       \mathbb E W_1(\mathcal L(N_S\mid\mathcal E),\mathcal L(N_S))
                               =o(\sqrt m).                        \tag{10}
$$
The same bound holds if a bounded number of specified links are additionally recorded, since the coefficient at any face is at most $2/\sqrt m$ in absolute value in (5).

Here is the smoothing fact we need. For an integer law $\mu$ write $\tau_h\mu$ for its translate. Conditional on all links except a compatible list of target edges, use [the two-outcome mixtures](WILSON_GROWING_TESTS.md#3-simultaneous-randomization-and-rank). After fixing the mixture choices and all remaining outcomes the assigned fair bits are independent. Given a deterministic list of $M\to\infty$ compatible targets, at least $c M$ of them are fair with probability $1-o(1)$ by [the availability estimate (5)](WILSON_EXPONENTIAL_TESTS.md#2-many-exceptions-are-exponentially-unlikely) and independent thinning. This applies simultaneously to two specified sublists of diverging sizes on the same compatible list by a union bound. The constants can be chosen common to both.

If at least $c m$ fair bits have coefficient of magnitude one, this leaves a translated binomial sum after fixing all other outcomes. Its distance in variation to its unit translate is at most $C/\sqrt m$ by unimodality and the central binomial coefficient bound. Negative signs merely translate the law, by complementing the corresponding bits. If at least $c m$ fair bits have coefficient of magnitude two, their sum with **one** independent fair single bit also has unit translate cost at most $C/\sqrt m$. Indeed the binomial masses are each split equally between two consecutive integers. With only double bits the cost is $C/\sqrt m$ for translation by two.

Let $s$ be the number of singly covered faces. If $s\to\infty$, the expected conditional variation cost of translating by any integer $h$ is at most
$$
                           C |h|/\sqrt m +o(1)                     \tag{11}
$$
where the error is independent of $h$. For $s\ge m/2$ greedily pack compatible single targets at mutual base distances greater than ten, retaining a constant fraction. Otherwise first take a sufficiently small constant fraction of the $s$ singles at such distances. Each deletes only a fixed number of potential double targets. Since at least $2m-s$ doubles were present, a fixed fraction of $m$ mutually separated double targets can still be chosen away from the selected singles. Use the preceding two binomial estimates on the good event and bound variation by two on the entire exceptional event. The choices can be made by disintegrating conditionally on all remaining links, including $\mathcal E$, so conditional Jensen gives (11) and its marginal version.

To use (10), convolve both integer laws with the uniform distribution on $\{0,\ldots,h-1\}$ for $h=\lfloor\epsilon\sqrt m\rfloor$. The smoothed laws have expected variation distance at most $2\,o(\sqrt m)/h$ because two translates of this uniform law cost at most twice their separation divided by $h$. The two individual smoothing costs are bounded by (11). Send $n\to\infty$ first and $\epsilon\downarrow0$ last. This proves (1) in this case.

If $s$ is bounded, write $N_S=2U+V$ with $V$ the signed sum over single faces. Include all their links as an extra record $\mathcal A$. Apply (10) with this record. Since $V$ is bounded, translating and dividing by two gives the same $o(\sqrt m)$ comparison for $U$ conditioned on $\mathcal E,\mathcal A$ versus its marginal. Take a compatible list of order $m$ double targets away from the bounded single set. The ordinary unit binomial argument now applies to $U$. Thus its expected variation dependence on $(\mathcal E,\mathcal A)$ vanishes. Also $\mathcal A$ itself decouples from $\mathcal E$ by [the sparse-link estimate](WILSON_SPARSE_LINKS.md#1-estimate). The joint conditional law of $(U,V)$ is therefore close in expected variation to the product of their marginals, by first conditioning on $\mathcal A$ and then integrating it out. The same is true of its marginal law. Push forward by $(u,v)\mapsto2u+v$ to obtain (1).

For bounded $m$ use the sparse-link estimate directly. The bounded and diverging subsequences for $m$ and $s$ exhaust all possibilities. The argument uses the orientation difference throughout. A general total count without that cancellation, or a general function of the individual bits, is outside this proof.

## 5. A necessary variance excess for an unrestricted count

The obstruction for the number of threshold crossings without the orientation cancellation can be isolated as a single scalar. Under §1 take the **total count on all six orientations on the whole ordinary torus** and its finite Gaussian counterpart. Define
$$
       \Delta=\limsup_n\frac1{n^4}
            \left(\operatorname{Var}\sum_f B_f-
                         \operatorname{Var}\sum_f B_f^G\right).
$$
The lower bound (2) gives $\Delta\ge0$. For any deterministic set $A$ of faces, one common threshold as above, arbitrary deterministic signs $\epsilon_f=\pm1$ and $N_A=\sum_{f\in A}\epsilon_f B_f$, we have
$$
 \limsup_n\mathbb E\|\mathcal L(N_A\mid\mathcal E)
                 -\mathcal L(N_A)\|_{\rm TV}
                  \le \min(2,C\Delta^{1/4}).                      \tag{12}
$$
Use the same separation convention now measured from $A$. In particular a centered function of this count bounded by one with $\limsup\nu_G(E\le\theta_n)\ge\delta>0$ under the slab assumptions in §1 would require $\Delta\ge c\delta^4$.

It suffices to consider finite $\Delta$. Put $T_n(p)=\widehat C(p)-\widehat C^G(p)$ in the six-dimensional raw-bit Fourier basis. By (2) each matrix is positive semidefinite up to adding $o(1)I$. The proof of (9) and its comparison work with any three distinct axes by relabeling. Thus at zero the quadratic forms on the differences between face types sharing an axis tend to zero. These differences span the sum-zero subspace since the adjacency graph is connected. Cauchy–Schwarz for the adjusted positive matrix shows that the restriction to this fixed subspace tends to zero in norm. On the vector of ones the upper limit of the quadratic form is $\Delta$. Hence its mixed entries against the sum-zero subspace tend to zero as well. Decomposing each coordinate vector into one sixth of the all-ones vector plus a sum-zero vector gives
$$
                  \limsup_n (T_n(0))_{\alpha\alpha}\le\Delta/36 .
$$
For each single raw bit, (7) applies without the orientation subtraction, as it uses boundedness and local limits only. The raw bit is either a cut or a reversal-even one-step mark in every axis. The same corner argument therefore bounds its diagonal residual by $o(1)$ at every limiting momentum except the origin, where the upper limit is at most $\Delta/36$. Bounding the norm of the adjusted matrix by its trace yields
$$
              \limsup_n\|C-C^G\|_{\rm op}\le\Delta/6 .
$$

For $m=|A|\to\infty$ apply (4) to the signs divided by $\sqrt m$. The limiting upper bound on $\mathbb E|Y-R|^2$ is $\Delta/6$ after the projection loss is sent to zero. The error in extending $R$ to the full Gaussian tends to zero in mean square. Using the conditional couplings as in (10) gives
$$
 \limsup_n\frac1{\sqrt m}
       \mathbb E W_1(\mathcal L(N_A\mid\mathcal E),\mathcal L(N_A))
                 \le 2\sqrt{\Delta/6}.
$$
All coefficients here have magnitude one, so (11) and smoothing at width $\lfloor\epsilon\sqrt m\rfloor$ bound the left side of (12) by $C(\epsilon+\sqrt\Delta/\epsilon)$ for every fixed $\epsilon>0$. Optimize or send $\epsilon$ to zero if $\Delta=0$. For bounded $m$ use the sparse argument. The spectral implication follows from the reflected pairing in §1.

This is a necessary condition for a surviving count signal. An upper bound $\Delta=0$ for the total threshold count is not supplied by the susceptibility of the unthresholded action. [Balanced counts](WILSON_BALANCED_COUNTS.md) and [three separated gaps](WILSON_COUNT_BANDS.md) avoid that extra assumption for other classes of supports. Under additional hypotheses on the prescribed construction, [the two-source estimate](WILSON_THRESHOLD_INSERTION.md#6-an-additional-choice-of-calendar-gives-saturation) gives $\Delta=0$ and [the joint extension](WILSON_STENCIL_SUMS.md#7-joint-histograms-and-overlapping-counts) treats finitely many histograms. General functions of all the individual bits on a dense slice remain open.
