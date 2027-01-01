# Long path observations on the true Wilson bridge

[Gemini pin (1.1a–b)](mass_gap_swarm_20261221/route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md) · [Single-link Fourier estimate](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products) · [Stationary bridge](WILSON_SHARP_PIN.md#6-from-the-bridge-to-a-tick-energy) · [Entropy estimate](WILSON_BRIDGE_ENTROPY.md)

**An upper bound for signals.** On the stationary Wilson bridge a large class of long-path pins is almost independent of the next exterior cut. The estimate is uniform over bridge times, radial weights, pin concentrations and rare readings. It applies even if the path products are normalized to unit quaternions before averaging. This handles a case left open by the [radial attenuation estimate](WILSON_SHARP_PIN.md#7-a-limitation-of-long-direct-path-products).

For these observations the conditional variance estimate alone suffices in the neutral transfer argument. Both the coarse Poincaré and posterior covariance estimates can be dropped. The conditional estimate still requires control of essentially every slow mode. The proof gives no such estimate for the nonlinear Wilson measure.

## 1. Which observations qualify

Let $U_{-1},U_0,U_1,U_2$ be consecutive spatial cuts of the **unprojected stationary** temporal-gauge Wilson chain $P$ with stationary law $\pi$ on an $n^3$ torus, $n\ge4$. The ordinary physical transfer is its restriction to invariant functions. Insert the [ambient bridge](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) at time $0\le s\le1$ between $U_0,U_1$,
$$
       X=(1-s)U_0+sU_1+\sqrt{s(1-s)/b}\,G ,
$$
where $b>0$ and $G$ has independent standard real Gaussian coordinates.

Take an ordered list of $M$ oriented paths on that spatial cut. For each path require at least $m$ distinct undirected links with all three properties.

* Each occurs just once on this path and on none of the **earlier** paths.
* No two of the $m$ chosen for this particular path lie on the same spatial plaquette.
* The choice and path order are fixed independently of the field.

The chosen links can occur on later paths. There is no plaquette restriction between different paths. If only the first property is known for $d$ links, a greedy choice gives at least $\lceil d/13\rceil$ satisfying the second, since each link has four spatial faces, each containing three other links.

Write $r_e=|X_e|$ and $Z_i$ for the ordered product of $X_e/r_e$ along the $i$th path, conjugating for reversed edges. Zero radii have probability zero. The observation $W$ is generated from $(r,Z)$ with independent extra randomness allowed. Require that **for each fixed $r$**, replacing the $Z_i$ by independent probability Haar variables gives a common reference law $\nu$ of $W$ independent of $r$.

Examples include the list $Z$ itself and the following coarse pins. Partition the paths into disjoint groups $G_j$ and form
$$
        h_j=\sum_{i\in G_j}a_i(r) Z_i,\qquad
         dT(W\mid X)=\prod_j\frac{e^{h_j\cdot W_j}}{Z_1(|h_j|)}\,dW_j .
$$
The real coefficients can be arbitrary finite measurable functions of the radii, including the factors $\kappa w_i\prod_{e\in i}r_e/\sqrt{1+c r_e^2}$ of Gemini's pin. Under the Haar replacement the sums are independent and rotationally invariant at fixed radii. Each output is Haar by equivariance, including for a zero sum. Normalized sums also work with independent Haar at zero. No bound on $\kappa$ or $c^{-1}$ enters.

## 2. A conditional density estimate on the bridge

Define
$$
 \beta=\left(\frac{20b}{20b+3}\right)^m,\qquad
 \delta=\frac{1+\beta}{(1-\beta)^3}-1,\qquad
 \epsilon=(1+\delta)^M-1 .
$$
For $\epsilon<1$, the conditional law satisfies
$$
 \boxed{\displaystyle
     1-\epsilon\le
        \frac{d\mathcal L(W\mid U_{-1},U_2)}{d\nu}\le1+\epsilon .}     \tag{1}
$$
All bounds below are uniform in $s$. Here is the step specific to the two interior Wilson slices.

**Simultaneous link rotation.** Hold the exterior cuts fixed. In $P(U_{-1},dU_0)P(U_0,dU_1)P(U_1,dU_2)$ the interior Perron factors cancel. The two interior spatial weights occur in full, with the three temporal Gaussian factors between adjacent cuts. Change variables at every link to
$$
 A_e=(U_0)_e,\qquad D_e=A_e^{-1}(U_1)_e,\qquad R_e=A_e^{-1}X_e .
$$
The two endpoint Haar elements become $dA_e\,dD_e$, and $R_e$ conditional on the endpoints has mean $(1-s)1+sD_e$ and isotropic covariance $s(1-s)/b$. Its law depends only on $D_e$. This remains true for the degenerate times $s=0,1$.

Condition on all $D,R$ in addition to the exterior cuts. Fix a path and also condition on all $A$ except its $m$ chosen links. Each free $A_e$ has a linear quaternion tilt. The middle temporal term depends only on $D_e$. The two exterior temporal terms each cost at most $b$ in tilt length. Four spatial plaquettes in each of the two slices each cost at most $b$, since $(U_1)_e=A_eD_e$ and left multiplication, right multiplication and conjugation are orthogonal real maps. Thus the free variables are independent tilted Haar spins with parameters of norm at most **$10b$**. The bridge orientation is $A_e R_e/|R_e|$, with the second factor fixed. This avoids any loss from small bridge variance near an endpoint.

**One path at a time.** For a single tilt of length $t\le10b$, the degree-$\ell$ Fourier matrix has norm $I_{\ell+1}(t)/I_1(t)$ for $\ell\ge1$, with the continuous value at zero. By the [single-link calculation](WILSON_GRAPH_EXCLUSION.md#2-the-actual-conditional-products),
$$
     \frac{I_{j+1}(t)}{I_j(t)}\le\frac{2t}{2t+2j+1}
          \le \frac{20b}{20b+3}\qquad(j\ge1).
$$
Inversion and translations preserve these norms. The product along the current path therefore has density within $\sum_{\ell\ge1}(\ell+1)^2\beta^\ell=\delta$ of Haar in uniform norm. Earlier products are fixed by the current conditioning. Average down to the exterior, $D,R$ and just the earlier products. The same bound holds for the conditional density given that smaller record. The chain rule now bounds the list density between $(1-\delta)^M$ and $(1+\delta)^M$. The lower bound is at least $1-\epsilon$. Since all radii are fixed by $R$, the stipulated Haar replacement and then averaging over $D,R$ prove (1).

**Large examples.** Take $n$ a multiple of $L$ with $n\ge 3L$. Every straight coarse link of spacing $L$ qualifies with $m=L$. To include many parallel paths per coarse link, take all transverse offsets in $\{1,\ldots,L-1\}^2$. Travel within the starting transverse plane to the offset, go straight for $L$ links and return within the final transverse plane. Every link on the straight run has both transverse coordinates off the coarse planes. No connector uses such a link, since a connector has a transverse coordinate on a coarse plane. Distinct straight runs share no links. Thus $M=3(n/L)^3(L-1)^2$ and $m=L$ work simultaneously in all three directions. The straight runs use a fraction $(1-1/L)^2$ of all spatial links. This concerns coarse products, with no access to the individual factors.

Since $\beta\le\exp[-3m/(20b+3)]$, one has $\epsilon=O(M\exp[-3m/(20b+3)])$ when this expression tends to zero. In particular $\log n=O(b)$ and $L/b^2\to\infty$ suffice in these examples. For $L=\exp(c_*b+o(b))$, $c_*>0$, the error decays faster than $e^{-Cb}$ for every fixed $C$.

## 3. Spectral upper bound and implication for the gap

For signal exclusion we only need $\delta<1$, even if $\epsilon$ exceeds one. For every exterior record $Y=(U_{-1},U_2)$ let $p_Y$ be the conditional density of $W$ against $\nu$. There are stronger moment bounds
$
 \int p_Y^{-1}\,d\nu\le(1-\delta^2)^{-M},\qquad
 \int p_Y^2\,d\nu\le(1+\delta^2)^M.                             \tag{1a}
$
Indeed at each step the conditional density is $1+w$ with $|w|\le\delta$ and Haar mean one. The reciprocal is at most $(1-w)/(1-\delta^2)$ and the mean square at most $1+\delta^2$. Integrate the joint density to either power backwards one product at a time. At fixed $D,R$ the output channel sends product Haar to $\nu$, so these two convex integrals can only decrease by conditional Jensen. Mixing over $D,R$ again preserves both upper bounds.

Set $a=1-(1-\delta^2)^M\le M\delta^2$. For any centered square-integrable reading $F(W)$,
$$
  \|\mathbb E[F\mid U_2]\|_\pi^2\le a\operatorname{Var} F.          \tag{2}
$$
To prove it, put $v(Y)=\mathbb E[F\mid Y]$. By Cauchy–Schwarz under the conditional law,
$
 |v(Y)-\mathbb E_\nu F|^2
 \le \operatorname{Var}(F\mid Y)\int(1-1/p_Y)^2p_Y\,d\nu
 \le \frac{a}{1-a}\operatorname{Var}(F\mid Y).
$
The reference mean exists by (1a). Average and use total variance to obtain $\operatorname{Var}v\le a\operatorname{Var}F$. Conditioning down to $U_2$ proves (2). The adjoint maps centered $f(U_2)$ to $\mathbb E[f(U_2)\mid W]$ with the same norm bound.

Let $\mathsf H=-\log P$ in tick units and $g(U_1)=\mathbb E[F\mid U_1]$. By the Markov property and reversibility $\mathbb E[F\mid U_2]=Pg(U_2)$. Thus for every $\theta\ge0$,
$$
 \boxed{\displaystyle
    \|\mathbf1_{[0,\theta]}(\mathsf H)g\|_\pi^2
        \le e^{2\theta}a\operatorname{Var}F .} \tag{3}
$$
Projection to a symmetry sector can only reduce the left side. This uses the stationary transfer energy and a reading projected onto the neighboring cut. The periodic signed-energy version follows below. It permits unbounded readings and arbitrarily rare events of finite positive variance. It excludes an appreciable low-energy signal in this class even if the slow spectrum exists.

**Signed energies in a periodic Wilson integral.** On a periodic time ring of $T\ge6$ ticks the same estimate holds for [the signed measure of a one-step insertion](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling),
$
    \boxed{\displaystyle
     \nu_{F-\mathbb E_T F}((-\infty,\theta])
        \le e^{2\theta}a\,\operatorname{Var}_T F .}               \tag{3a}
$
Use the ordinary projected transfer with the observation on a temporal-gauge step and its reflected copy, including reversed bridge time in the reflection. One may integrate the auxiliary randomness in the insertion. A physical reading is invariant under the common spatial gauges, or one may explicitly average the marked step over its endpoint frames. The variance on the right is for one original reading, including its randomness.

To check the conditioning, form a block of three consecutive steps with the reading on the middle step. In temporal gauge the interior law given the two end cuts is precisely the one used in §2. In the projected law, integrating the three temporal frames gives a mixture of such blocks with rotated boundary cuts. Indeed the unmarked kernels commute with the gauge projections, and the marked kernel with independent endpoint projections is $\Pi A\Pi$. Inside the block the two exterior projections can therefore be moved to the ends. The bounds (1a) hold uniformly and survive this mixture.

Use two disjoint three-step interiors, the second reflected, with a free gap of two ticks between the marked steps and the remaining $T-4$ ticks on the other side. Condition on all their bounding cuts. The interiors are independent, including at $T=6$ when the two blocks have both boundaries in common. By the preceding variance estimate each conditional mean has variance at most $a\operatorname{Var}_T F$. Hence their covariance is at most this quantity. By the transfer trace the covariance equals $\int e^{-2E}\,d\nu_{F-\mathbb E_T F}(E)$, a nonnegative weighted sum with $E=E_i-E_j$. Keeping the terms $E\le\theta$ proves (3a), including negative energies and the zero difference.

**A numerical upper bound from integers.** Take $b=4$, $L=2048$, $n=8192$ and all the interior parallel paths of §2. There are $M=804\,520\,128$ products. At $\theta=1$ the coefficient in (3) and (3a) is **less than $10^{-54}$**. Indeed $\beta=(80/83)^{2048}<1/100$ gives $\delta\le5\beta$. The coefficient is at most $8M(5\beta)^2$ using $e^2<8$. The [integer check](scripts/wilson_bridge_paths.py) verifies the strict inequality by rational arithmetic. The bound is for information from these products at the stated side and coupling. No simulation of this volume is involved.

**Converse for the conditional step.** For a centered unit eigenfunction $P f=\lambda f$, $\lambda>0$, write $u_s(X)=\mathbb E[f(U_1)\mid X]$, $J_s=\|u_s\|^2$. The bridge and future transition are conditionally independent given $U_1$. Thus
$$
  \lambda\mathbb E[u_s\mid W]=\mathbb E[f(U_2)\mid W],\qquad
  \mathbb E\operatorname{Var}(u_s\mid W)
              \ge J_s-a/\lambda^2\ge\lambda^2-a/\lambda^2 .       \tag{4}
$$
The last step is the [bridge martingale bound](WILSON_SHARP_PIN.md#6-from-the-bridge-to-a-tick-energy). For slow modes the fraction removed by conditioning is at most $a/\lambda^4$.

Suppose $a\le1/8$ and the following averaged conditional estimate holds on a measurable set $J\subset(0,1)$ for the relevant eigenfunctions, with positive constants $A_s$,
$$
     \mathbb E\operatorname{Var}(u_s\mid W)
                       \le A_s\int|\nabla u_s|^2\,dp_s .          \tag{5}
$$
When $\lambda^2\ge1/2$, (4) is at least $1/4$. Integrating (5) with the [exact isometry](external/yang_mills/WilsonBrownianBridgeAndSpatialSweep.txt) gives $b(1-\lambda^2)\ge\int_J(4A_s)^{-1}ds$. For smaller $\lambda$ the energy already exceeds $(\log2)/2$. The first excited tick energy in the chosen invariant sector therefore satisfies
$$
 \boxed{\displaystyle
   \gamma\ge\min\left\{\frac{\log2}{2},\ \frac1{8b}
                                            \int_J\frac{ds}{A_s}\right\}.} \tag{6}
$$
The transfer on a finite spatial volume is compact, so eigenfunctions suffice. In the [neutral logarithmic window](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) of the [sharpened pin calculation](WILSON_SHARP_PIN.md#6-from-the-bridge-to-a-tick-energy), this leaves only the losses $\alpha+\zeta$ from $A_s$ and $|J|$ in the exponent. There is no uniform pin, covariance or coarse Poincaré hypothesis. Equation (4) shows precisely why the remaining estimate is strong.

## 4. Removing the observation cost from the trace recurrence

There is a corresponding estimate for the **tilted** law in [the entropy argument](WILSON_BRIDGE_ENTROPY.md#2-information-under-the-squared-kernel). Denote the projected transfer by $Q=\Pi P$, let $y_k=\log\operatorname{Tr} Q^{2k}$ and use $u_s(x,y),A_s,q_s$ as in that note. Here $A_s$ means the squared norm of the kernel, unrelated to the variance constant in (5). For $k\ge2$,
$$
 u_s(x,y)=\mathbb E[Q^{k-1}(U_2,y)\mid X=x]
$$
because $P Q^{k-1}=Q^k$. Conditional Jensen and (1) give the following domination of measures,
$$
 q_s(dw,dy)\le
     \frac{1+\epsilon}{A_s}\,\nu(dw)
                \left(\int Q^{k-1}(u,y)^2\,\pi(du)\right)\pi(dy).
$$
Indeed square the displayed conditional mean, bound it by the conditional second moment and use that $W$ is sampled from $X$. One can now disintegrate over $U_2$ in the original stationary law. The measure in the second factor has total mass $e^{y_{k-1}}$. Taking relative entropy against the normalized product proves
$$
                I_{q_s}(W;Y)\le\log(1+\epsilon)+y_{k-1}-\log A_s .
$$
This avoids a bound proportional to the number of pins. In [the conditional entropy test (5)](WILSON_BRIDGE_ENTROPY.md#3-exact-one-step-estimate), let $\tau_k=bD_k/|J|$. Combine the new bound with (3) there and integrate. Since $y_k\le y_{k-1}$,
$$
 (2+\tau_k)y_{k+1}
     \le d_k+\log(1+\epsilon)+y_{k-1}+\tau_k y_k
     \le d_k+\log(1+\epsilon)+(1+\tau_k)y_{k-1}.                  \tag{7}
$$
For instance a bounded defect $d_k+\log(1+\epsilon)\le B$ and $\tau_k\le T$ for $k_0<k<r$ imply
$$
     y_r\le B+(y_{k_0}-B)_+
                 \exp[-\lfloor(r-k_0)/2\rfloor/(2+T)]
$$
by iterating on each parity. This can be used in the second interval of [the short-clock argument](WILSON_BRIDGE_ENTROPY.md#4-a-scale-dependent-sufficient-estimate). The conditional entropy budget still needs proof.

## 5. Limits of the exclusion

The proof uses a supply of links occurring once on each new path. It does not treat an arbitrary family of overlapping small loops, an iterated interacting block transformation or a general function of the full cut. For example recording each spatial link separately defeats the long-product estimate. A vanishing projection in (3) alone cannot exclude slow eigenfunctions orthogonal to this observation class.

A [separate attenuation argument](WILSON_SYM9_ATTENUATION.md) covers the overlapping, unnormalized iterated nine-path map without the ordered-path hypothesis.

The [Lean audit](UnifiedTheory/Audit/WilsonBridgePaths.lean) checks the reciprocal chord, the variance and power inequalities, the conditional lower bound and the numerical estimate at $b=4$. The Wilson conditioning, Fourier analysis and transfer identities are analytic inputs. The [finite checks](scripts/wilson_bridge_paths.py) reproduce the [record](data/wilson_bridge_paths.json). They exercise the actual two-slice link algebra, path geometry and information estimates. The physical conditional inputs in (5) and (7) remain analytic questions.
