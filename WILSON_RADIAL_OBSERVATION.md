# How much does a noisy pair of moving time slices forget?

31 December 2026 (New York) · Proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier open strip](WILSON_MIDPOINT_WINDOWS.md) · [Passage to fields](WILSON_LOCAL_TO_SELECTED.md) · [Checks](scripts/check_wilson_radial_observation.py) · [Record](data/wilson_radial_observation.json) · [Lean](UnifiedTheory/Audit/WilsonRadialObservation.lean)

## 1. What can be proved on the original measure

Work on the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson cube at the actual coefficient $b>0$. The spatial and temporal sides have $L=PD$ ticks, with $L$ even, $P$ physical units and $D$ ticks per unit. Put $S=L^3$. Keep all sectors, the measure and the coefficient fixed in each observation experiment. For the limiting assertions, first $D\to\infty$ at each fixed retained $P$, then $P\to\infty$, with $b\asymp\log D$ at fixed $P$. The limits are on the field extraction.

Let $F$ be a real gauge-invariant reading with $|F|\le1$ supported in a fixed physical slab between times $-wD$ and $0$, $w$ a positive integer. It may change at every mesh. Move two complete spatial cuts outward in opposite time directions. Write
$$
 Y_i=(X_{-wD-i},X_i),\qquad f_i=\mathbb E[F\mid Y_i],\qquad
 v_i=\operatorname{Var}(f_i).
$$
While the two cuts remain separated in the complement, the sequence $F,Y_0,Y_1,\ldots$ is Markov. The time-slice conditional independence follows by dividing the plaquettes on each side of a complete cut, with its spatial weight split between the two sides. In particular $\mathbb E[f_i\mid Y_{i+1}]=f_{i+1}$ and $v_i$ decreases. All cut functions have gauge-invariant versions.

Between $Y_i$ and $Y_{i+1}$ observe both outward steps. In each, transport the second cut by its temporal links to the frame of the first. Concatenate the two sums of the framed cuts into $Z_i\in\mathbb R^{24S}$, and put
$$
 O_{i,s}=\sqrt s\,Z_i+G_i,\qquad
 V_i(s)=\operatorname{Var}(\mathbb E[F\mid O_{i,s}]),\qquad
 r_i(s)=\mathbb E\|\operatorname{Cov}(F,Z_i\mid O_{i,s})\|^2 ,
$$
where $G_i$ is independent standard Gaussian noise. Each strength uses the original prior. Condition on the index $i$ when making predictions. The [Gaussian derivative identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) gives $V_i'=r_i$ and $V_i(0)=0$. The middle step does not require reconstruction of the gauge-variant field.

Fix an integer $R>0$, put $k=RD$ and $I_j=\{jk,\ldots,(j+1)k-1\}$. For $0<c<1/\sqrt6$ use
$$
 0\le s_-=o(b/\sqrt S),\qquad
 s_+=b(1-c\sqrt{\log k/S}),\qquad \zeta=(1-\sqrt6 c)^2.
$$
For every fixed $n$ take $0\le j<n$ with $P>w+2nR+2$. Set
$$
 A_j(F)=\frac1k\sum_{i\in I_j}\int_{s_-}^{s_+}r_i(s)\,ds .
$$
We obtain the following estimate uniformly over the readings, all the indicated $j$ and all sufficiently fine meshes at fixed $P$.
$$
 \boxed{\displaystyle
 0\le\frac1k\sum_{i\in I_j}v_i-A_j(F)
    \le C S(s_-^2/b^2+s_-^4)+C_c k^{-\zeta}=:\epsilon .}            \tag{1}
$$
In particular $v_{(j+1)k}\le A_j+\epsilon\le v_{jk}+\epsilon$. There is no short-pressure, signed-source, spectral-gap or opposite-slab assumption in (1). The $b^{-2}$ term uses the [finite one-face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Sections 2–3 prove the estimate. Sections 4–8 give consequences for a gap, with the dynamical inequality still open.

**Improved endpoints.** For the odd tests (16) and the affinity argument in §7, one can now use $s_-=o(b/L)$ by [the profile estimate](WILSON_RADIAL_PROFILES.md#1-statement) and $0<c<1/\sqrt3$ by [the change of frame](WILSON_RADIAL_FRAME.md#1-a-wider-interval-at-high-strength). Replace the first error in (1) by the right side of the profile estimate and the second by $k^{-(1-\sqrt3 c)^2+o(1)}$. In §7 the additional reading $f|f|$ is odd too. Under the additional reference and strip assumptions of [the two-replica calculation](WILSON_COLLECTIVE_PRESSURE.md#two-simultaneous-outward-steps) on the actual scales, the low-strength bound can reach $s_-=C_1 N^{-.709}$ for comparable $N$ there. The high-strength improvement applies to all unit bounded gauge-invariant readings. For the non-odd tests of §§4–6 retain the original low-strength estimate.

## 2. Why averaging gives the far endpoint

Conditional on $Y_i$ the reading and the new steps are independent. At $s=b$ one can insert the output between the pairs of cuts in the Markov chain:
$$
      F\ \longrightarrow\ Y_i\ \longrightarrow\ O_{i,b}\
                                   \longrightarrow\ Y_{i+1}.
$$
Here is the verification with the frames retained. On each step $x,y$ with temporal links $u$, let $y^u$ be the second spatial array transported into the first frame. There are $3S$ unit quaternions in an array. The middle factor including the observation likelihood relative to standard Gaussian becomes
$$
 e^{b x\cdot y^u}
 e^{\sqrt b\, h\cdot(x+y^u)-b\|x+y^u\|^2/2}
     =e^{-3Sb} e^{\sqrt b\,h\cdot x}e^{\sqrt b\, h\cdot y^u}.
$$
The temporal link integration is now on the outer side alone. Doing this at both ends leaves one factor depending on the inner region and one on its complement at fixed outputs. This proves conditional independence even though the two cuts within each pair can be strongly dependent. At lower strengths $Y_i$ still screens the reading from the observation. By projection,
$$
      v_i\ge V_i(b)\ge v_{i+1},\qquad
      \sum_{i\in I_j}[v_i-V_i(b)]\le v_{jk}-v_{(j+1)k}\le1.         \tag{2}
$$
The averaging is essential. A single prescribed lattice step need not have error $O(1/k)$ by this argument.

Let $g_i$ be the optimal predictor of $f_i$ at $b$. It equals the conditional mean of $F$. Its squared error $U=|f_i-g_i|^2\le4$ has mean $v_i-V_i(b)$. At $s=b(1-\delta)$ feed the rescaled observation $\sqrt{b/s}\,O_{i,s}$ to the same predictor. Given the field the mean of the Gaussian is unchanged, and the variance per component goes from $1$ to $(1-\delta)^{-1}$. The $p$-th moment of the density ratio under the old law is $((1-\delta)^p/(1-p\delta))^{12S}$ if $p>1$ and $p\delta<1$. Hölder, followed by concavity in the original risk and (2), gives
$$
 \frac1k\sum_{i\in I_j}(v_i-V_i(s))
 \le 4^{1/p} k^{-(1-1/p)}
      \exp\!\left(\frac{12S}{p}
               [p\log(1-\delta)-\log(1-p\delta)]\right).
$$
For $s\ge s_+$ up to $b$ the exponent is at most $6(p-1)c^2\log k+o(1)$ by Taylor expansion. Take $p=1/(\sqrt6 c)$ to get the last term of (1). The proof works also with $F$ taken to be any unit bounded gauge-invariant reading of $Y_{jk}$ at the start of just that block. It then starts with $v_{jk}=\operatorname{Var} F$.

The constant $1/\sqrt6$ is sharp for an argument transferring **arbitrary** bounded losses using only their old mean. In dimension $d=24S$ take $\delta=\sqrt{\log k/(6S)}$ and the indicator of a squared noise norm at least $d/(1-\delta)$. Under the old law its probability is bounded by
$$
 \exp\big\{-d[(1-\delta)^{-1}-1+\log(1-\delta)]/2\big\}\le k^{-1}
$$
by the chi-square exponential moment. Under the rescaled law it tends to $1/2$ by the central limit theorem. This does not exclude a better estimate for the actual Wilson predictors.

## 3. A direct low-strength estimate

The following argument treats the two planes jointly. Apply fresh independent Haar gauge transformations at the vertices on the two first slices before observing. In the transported frames each $z_e$ transforms as $g_x z_e g_y^{-1}$. The joint law with $F$ is unchanged. Condition on the entire original field before this random gauge is drawn. The output density is a mixture of unit-variance Gaussians, all with the same total squared mean $s\sum_e d_e$, where $d_e=|z_e|^2=2+2W_e$ and $W_e$ is the temporal plaquette half-trace. Use the reference Gaussian $\Gamma$ of covariance $(1+s)I$.

For the conditional output density $p_z$ relative to $\Gamma$, completing the square and reducing two independent gauges to their relative gauge gives
$$
 \int p_z^2 d\Gamma
 =\left(\frac{(1+s)^2}{1+2s}\right)^{2M}
     \exp\!\left(-\frac{s^2}{1+2s}\sum_e d_e\right)
     \mathbb E_g\exp\!\left(\lambda\sum_{e=xy}
                         z_e\cdot (g_x z_e g_y^{-1})\right),        \tag{3}
$$
where $M=6S$ is the number of edge slots and $\lambda=s(1+s)/(1+2s)$. Orient the graph bipartitely, using quaternion conjugation on both sums in the inner product when reversing a link. In particular this operation preserves inner products and norms. The graph is simple for $L\ge4$.

Condition on the gauges at odd vertices. The sum in the last exponential becomes $\sum_{x\ {\rm even}}g_x\cdot B_x$, where $B_x$ is a sum over neighbors of linear orthogonal transforms of independent odd gauges, each with coefficient $d_e$. This follows because left and right multiplication by a quaternion scale Euclidean norms by its modulus. Thus $|B_x|\le24$ and $\mathbb E\sum_x|B_x|^2=\sum_e d_e^2$, by centering and distinct neighbors. For a uniform point on $S^3$, its even directional moments divided by those of a Gaussian with covariance $I/4$ are at most one, by the factors $4,6,\ldots,2j+2$ in the degree-$2j$ denominator. Consequently the even-vertex integral is bounded by $\exp(\lambda^2\sum_x |B_x|^2/8)$. Changing one odd gauge changes at most six terms of this last sum, by at most $6\cdot24^2$ in total. Revealing the odd gauges successively and applying the bounded-variable exponential inequality to each centered increment gives
$$
 \log\mathbb E_g e^{\lambda\sum_e z_e\cdot(g_x z_e g_y^{-1})}
        \le \frac{\lambda^2}{8}\sum_e d_e^2+C S\lambda^4 .
$$
For small $s$ the coefficient of $s^2$ in the log bound from (3) is, per edge,
$$
        2-d_e+d_e^2/8=(1-W_e)^2/2 .
$$
We can bound the remainder one order more sharply. Use $2\log((1+s)^2/(1+2s))\le 2s^2/(1+2s)$ and $\lambda^2=s^2/(1+2s)+s^4/(1+2s)^2$. The principal upper bound is the displayed quadratic times $s^2/(1+2s)$, with total upper error $O(Ss^4)$ since $d_e\le4$. The average of $\log\int p_z^2d\Gamma$ bounds the mutual information of the field before the fresh gauges with the final output, by Jensen and the relative entropy chain rule. The finite face bound gives $\mathbb E(1-W_e)^2\le C/b^2$ for the ordinary Wilson measure. Conditional Pinsker for $|F|\le1$ now gives
$$
                     V_i(s)\le C S(s^2/b^2+s^4).                    \tag{4}
$$
This vanishes at $s_-$ since $b\asymp\log D$. Subtracting the two endpoint errors proves (1).

## 4. A sufficient inequality with no prescribed small constant

Use one reading $F$ at successive physical distances. For $i\in I_j$ put
$$
 \begin{aligned}
 d_{j,i}(s)&=v_{jk}-V_i(s)
       =\mathbb E\operatorname{Var}(f_{jk}\mid O_{i,s}),\\
 J_{j,i}&=\int_{s_-}^{s_+}\frac{r_i(s)}{d_{j,i}(s)}\,ds,\qquad
 h_j=\frac1k\sum_{i\in I_j} e^{-J_{j,i}} .
 \end{aligned}                                                       \tag{5}
$$
If $v_{jk}=0$, put $J_{j,i}=0$. Otherwise $d_{j,i}>0$ at finite mesh by the strictly positive Gaussian likelihood. The projection identity holds by conditional independence given $Y_{jk}$. The numerator is also the squared conditional covariance of $f_{jk}$ with the signal averaged over outputs.

Here is a sufficient **open** inequality. For each $w$ let $\mathcal F_w$ consist of the unit bounded real gauge-invariant local readings in the indicated slab and a spatial box of side at most $w$ in physical units. Require the same $0<\eta<1$ and integer $R>0$ for all $w$, allowing a different unbounded sequence of $n$ for each $w$.
$$
 \boxed{\displaystyle
   \limsup_{n\to\infty}\ \liminf_{P\to\infty}\ \liminf_{D\to\infty}\
       \inf_{F\in\mathcal F_w}\frac1n\sum_{j=0}^{n-1}h_j(F)\ \ge\eta .} \tag{6}
$$
A fixed positive fraction $\theta$ of the $nk$ terms satisfying $J_{j,i}\le B$ for any fixed finite $B$ gives $\eta=\theta e^{-B}$ or any smaller positive number. With the bounded-reading passage of §5 the mass above the selected vacuum is at least
$$
                  m_*=-\frac{\log(1-\eta)}{2R}.                     \tag{7}
$$

Indeed integration of the logarithmic derivative gives
$$
 V_i(s_+)=(1-e^{-J_{j,i}})v_{jk}+e^{-J_{j,i}} V_i(s_-).
$$
The trivial case $v_{jk}=0$ satisfies it too. By (1)–(2) and nonnegativity of the earlier contribution,
$$
 \begin{aligned}
 v_{(j+1)k}&\le (1-h_j)v_{jk}+\epsilon,\\
 v_{nk}&\le v_0\prod_{j<n}(1-h_j)+n\epsilon
       \le \left(1-\frac1n\sum_{j<n}h_j\right)^n+n\epsilon .        \tag{8}
 \end{aligned}
$$
For a stronger sufficient condition impose $\operatorname{Var}(\mathbb E[Z_i\cdot e\mid O_{i,s},Y_{jk}]\mid O_{i,s})\le a_{j,i}(s)$ for every unit direction $e$ simultaneously at almost every output, with $\int a_{j,i}\le B$ on the indicated fraction. Conditional Cauchy–Schwarz, choosing the direction of the covariance vector separately at each output, then bounds $J_{j,i}$. One may instead average the maximum directional variance with weight $\operatorname{Var}(f_{jk}\mid O_{i,s})/d_{j,i}(s)$ at each strength. Neither bound has been established for the middle interval.

## 5. From the decay of predictions to physical energy

The complement of the final pair contains every fixed local reading translated to times strictly after $nR$ with a fixed later margin for all sufficiently large $P$. Conditional independence and Cauchy–Schwarz therefore give
$$
          |\operatorname{Cov}(F,H)|^2\le v_{nk}\operatorname{Var}(H) \tag{9}
$$
for readings $H$ on that exterior. Take $F$ to be the reflection of a real bounded word in the positive-time box, and $H$ to be that word translated by $nR$, with fixed positive end margins. For the centered word its reflected covariance has a positive spectral representation at finite mesh,
$$
           C(nR)=\int e^{-nR E}\,d\nu(E)\ge0 .                      \tag{10}
$$
Here $E$ is a **signed** physical energy difference. Indeed if the insertion over $wD$ ticks is $B$ in Perron units, use $B_c=B-\mathbb E[H]Q^{wD}$. The pairing is the trace of $B_c^*Q^{nk}B_c Q^{L-2wD-nk}$ divided by $z(L)$ with the choice of orientation defining $B$. Its summands are $|(B_c)_{ij}|^2 q_j^{L-2wD}(q_i/q_j)^{nk}/z(L)$ in a real transfer basis. Free padding eliminates null eigenvectors. Subtracting the constant changes only the zero-difference band. A complex test can be treated by real and imaginary parts and the triangle inequality for the spectral projection. Gauge averaging a local word over vertices within its support leaves disjoint reflected pairings unchanged because those vertices can be averaged independently.

For any $E_0>0$ the uncentered spectral mass in $(0,E_0]$ is bounded by $e^{nR E_0}\sqrt{v_{nk}}$ by (9)–(10) for a unit real reading. For each successful $n$ in (6) take the two ordered upper limits of this bound. The absolute error $n\epsilon$ vanishes at each fixed $n$. Given $\eta'<\eta$ we obtain at most
$$
               \big[e^{R E_0}\sqrt{1-\eta'}\big]^n .
$$
For $E_0<m_*$ take $\eta'$ close enough to $\eta$ and then $n$ arbitrarily large. This proves the bounded-reading spectral exclusion. No assumption on the signs of energy differences is needed.

The last implication to (7) uses the [bounded local test theorem](WILSON_LOCAL_TO_SELECTED.md#1-statement), **including** its approximation of physical primary words by bounded local readings (M20), its copy estimates, ordered limits, continuation and phase selection. The bound $|F|\le1$ does not cover unbounded primary insertions by itself. We have not verified those construction hypotheses here. If bounded centered local vectors tested in (10) already have dense span in the physical vacuum complement and their reflected correlations converge, the spectral theorem gives the gap directly on that space.

**A necessary prediction pattern if the physical gap fails.** Under the stated passage hypotheses, if arbitrarily low positive energies survive in the selected theory, for every $\eta>0$ and fixed $R$ there must be a fixed box size $w$ at which (6) fails. For all sufficiently large $n$ there are then arbitrarily large retained periods and arbitrarily fine meshes at those periods with a single $F$ having mean $h_j$ below $\eta$. At most a fraction $\eta e^B$ of its $nk$ positions can have $J_{j,i}\le B$ for any fixed $B>0$. The same reading must account for this pattern through the distances up to $nR$. The box size may depend on the tolerance and $R$. The readings may change with the tests. This conclusion does not assert a probability lower bound on the variance.

## 6. A binary test using the same cube

There is a different sufficient condition involving only discrimination of **one binary label**. It avoids dividing by the unknown $d_{j,i}$. For a gauge-invariant event $E$ of the inner pair $Y_{jk}$, put $p=\Pr(E)\in(0,1)$. Fix $i\in I_j$. Let $P_s,Q_s$ be the two output densities given $E,E^c$ relative to standard Gaussian measure $\gamma$. Define their affinity $H_i(s)=\int\sqrt{P_sQ_s}\,d\gamma$ and the probability law $\omega_s$ proportional to $\sqrt{P_sQ_s}\,d\gamma$. For the same output $h$ let $m_\pm(s,h)$ be the two conditional means of $Z_i$ given respectively $E$ or $E^c$ and $O_{i,s}=h$. Set
$$
       B_i(E)=\int_{s_-}^{s_+}\mathbb E_{\omega_s}
                  \|m_+(s,h)-m_-(s,h)\|^2\,ds .
$$
Exactly,
$$
          H_i(s_+)=H_i(s_-)\exp(-B_i(E)/8).                        \tag{11}
$$
To see this let $t=\sqrt s$. Each density satisfies $t\partial_t P=-(\Delta_h-h\cdot\nabla_h)P$ as for the Gaussian response. The quadratic differential of $\sqrt{P Q}$ on $(a,d)$ is $-\sqrt{P Q}(a/P-d/Q)^2/4$. Gaussian integration by parts and $\nabla\log P_s=t m_+$, $\nabla\log Q_s=t m_-$ give (11). The signals are bounded at fixed mesh, so polynomial factors times $e^{C(1+|h|)}$ dominate the required likelihoods, reciprocals and derivatives on compact strength intervals. The same identity holds at a zero lower endpoint by continuity.

Fix $0<\lambda\le1$. For every fixed $w,j$ suppose the following defect tends to zero in ordered upper limit, with a common $\lambda$ and $R$:
$$
 e_j=\sup_E p(1-p)\left(\lambda-\frac1k
                      \sum_{i\in I_j}e^{-B_i(E)/4}\right)_+ .       \tag{12}
$$
Only events of $Y_{jk}$ are tested. Equivalently one may require the bound up to vanishing errors for each fixed $0<p_*\le p\le1-p_*$ separately. The factor $p(1-p)$ absorbs rarer events. For example an upper bound $B$ on the mean cost would give $\lambda=e^{-B/4}$. No prescription requires $B$ small. The input (12) remains open.

At any strength Bayes' rule and Cauchy–Schwarz give
$$
 \mathbb E\operatorname{Var}(\mathbf1_E\mid O_{i,s})
 =p(1-p)\int\frac{P_sQ_s}{pP_s+(1-p)Q_s}\,d\gamma
 \ \ge\ p(1-p)H_i(s)^2 .
$$
Also $1-H_i^2\le2\,\mathrm{TV}(P_s,Q_s)$ with probability normalization. Multiplying this by $p(1-p)$ gives at most the mean absolute deviation from $p$ of the predicted bit, since this deviation equals $2p(1-p)\,\mathrm{TV}$. By (4) at $s_-$ this error is $o(1)$ uniformly in $E$. By (2) and the late observation estimate, the variance remaining at the outer pair $Y_{(j+1)k}$ is at least the average of the variances remaining at $O_{i,s_+}$ minus $C_c k^{-\zeta}$. Therefore
$$
     \mathbb E\operatorname{Var}(\mathbf1_E\mid Y_{(j+1)k})
       \ \ge\ \lambda p(1-p)-e_j-o(1).                             \tag{13}
$$

To pass from events to general readings, set $U=Y_{jk}$ and sample $U'$ independently with the same conditional law as $U$ given $Y_{(j+1)k}$. The pair is exchangeable. Use $f=f_{jk}$ and let $m$ be a median of $f(U)$. For either $g=(f-m)_+$ or $g=(m-f)_+$, put $M=\mathbb E g^2$ and $\mathcal D=\mathbb E(g(U)-g(U'))^2/2$. The level sets $E_t=\{g^2>t\}$ have probability at most $1/2$. Integrating twice (13) for those sets over $0\le t\le4$ gives
$$
 \begin{aligned}
 \lambda M-8e_j-o(1)
   &\le \mathbb E|g(U)^2-g(U')^2|\\
   &\le \sqrt{2\mathcal D(4M-2\mathcal D)} .
 \end{aligned}                                                       \tag{14}
$$
Indeed for an indicator, twice the conditional variance averaged over the outer pair is its probability of disagreement across $U,U'$. The last step is Cauchy–Schwarz applied to the difference and sum. In every subsequential limit,
$\mathcal D\ge(1-\sqrt{1-\lambda^2/4})M$, including $M=0$. The two energies add to at most the energy of $f$ since the two parts have oppositely ordered increments. The two second moments sum to $\mathbb E(f-m)^2\ge v_{jk}$. The energy of $f$ is exactly $v_{jk}-v_{(j+1)k}$ by the Markov property. We obtain
$$
 v_{(j+1)k}\le \sqrt{1-\lambda^2/4}\ v_{jk}+o(1),
 \qquad
 m_*\ge -\frac{\log(1-\lambda^2/4)}{4R} .                          \tag{15}
$$
The mass conclusion uses iteration at fixed $n$ followed by §5 with its hypotheses. Throughout this section $o(1)$ denotes errors tending to zero in the ordered limits in §1. In fact (12) need only hold for the above level sets of predictions of the original local readings, uniformly over those readings. There is no need to test all measurable subsets of the complete cut to use this argument.

## 7. Testing only the direction of time

### A single kind of local event

In (6) we can restrict the infimum to
$$
           F=\mathbf1_A-\tau_1\mathbf1_A,                          \tag{16}
$$
where $A$ is an arbitrary local gauge-invariant event **invariant under time reversal** through the center of its own slab. Use a slab one physical unit wider for $F$, then place it as in §1. Time reversal here is the bare geometric action, reversing link orientations where appropriate. The reading (16) is real and odd under this enlarged reversal. We may use (16) in the level-set version of (12) too.

Work at fixed $0<a_0<a_1<m_*$ and use (9)–(10). The reflected spectral mass on this band tends to zero uniformly for the tests (16) in every fixed box by the infimum in (6) or the uniform version of (12). Include fixed symmetric end padding. For an even real reading $|G|\le1$ the normalized difference $\partial G=(G-\tau_1G)/2$ is the uniform average of (16) over $A=\{G>t\}$ with $-1\le t\le1$. The square root of the finite spectral mass in the band is a seminorm, so the conclusion passes to $\partial G$ before taking limits.

For a real unit bounded reading $H$, write $H=H_++H_-$ using its even and odd parts under reversal in the padded slab. Apply the preceding conclusion first to $G=H_+$ and then to $G=\partial H_-$. The latter is even on its enlarged slab. Indeed if $H$ has parity $\sigma$, then $\partial H$ has parity $-\sigma$. If the insertion for a reading is $B$, the insertion for its difference is $(BQ^D-Q^DB)/2$ in one time orientation. Increasing the width by $D$ ticks cancels the factor $q_j^{2D}$ in the squared matrix element via the weight in (10). Thus, for the uncentered finite spectral measures on the band,
$$
   d\nu_{\partial^r H}(E)
     =\left(\frac{(1-e^{-E})^2}{4}\right)^r d\nu_H(E).              \tag{17}
$$
Use $r=1$ on the even part and $r=2$ on the odd part. Divide by the strictly positive minima on $[a_0,a_1]$ and use the seminorm again. This proves exactly the exclusion needed in §5. No uniform division near zero is valid. Taking a difference cancels *all* equal-energy matrix elements, including off-diagonal ones in a degenerate subspace. We make no claim that the predictions themselves have lost all stationary information.

### Distinguishing two reflected laws

Here is an alternative to (6) and (12). For each test (16) fix $j$ and put $f=f_{jk}$, $v=v_{jk}$. Reflection swaps the cuts, and $f$ is antisymmetric by conditional expectation. Hence $\mathbb E f=0$ and $\mathbb E f_+^2=\mathbb E f_-^2=v/2$ for its positive and negative parts. This also makes zero a median in §6, and only the positive thresholds $\{f>t\}$ for $t\ge0$ need testing in the level-set version of (12).

At $v>0$ weight the ordinary field by $2 f_+^2/v$ and $2 f_-^2/v$ respectively. These are probability laws interchanged by reflection. With the frames chosen from the inner slices they induce output laws interchanged by a swap of the two arrays. Define $B_{j,i}^{\rm rev}$ by the integral above (11) for these two laws. It integrates the squared difference of two **signal predictions** at the same observed arrays, with the normalized geometric mean of the output laws as weight. Put
$$
   W_{j,i}=e^{-B_{j,i}^{\rm rev}/4},\qquad
   \overline W=\frac1{nk}\sum_{j<n}\sum_{i\in I_j} W_{j,i}.
$$
Put $W_{j,i}=1$ at $v=0$. If for every fixed box size
$$
  \boxed{\displaystyle
     \limsup_n\liminf_P\liminf_D\inf_{A\ {\rm in}\ (16)}
                    \overline W\ \ge\eta>0,}                        \tag{18}
$$
with common $R,\eta$, then under the hypotheses of §5,
$$
       m_{\rm selected}\ \ge\
          -\frac{1}{2R}\log\!\left(\frac{1+\sqrt{1-\eta}}2\right).  \tag{19}
$$
In particular, it would suffice that some fixed positive fraction of the positions have cost bounded by *any* fixed finite constant on the indicated sequences. The hypothesis (18) is **open**.

To prove this let $a=\mathbb E[f_+^2\mid O_{i,s}]$ and $d=\mathbb E[f_-^2\mid O_{i,s}]$. The squared conditional mean of $f$ is at most $\max(a,d)$, since the two nonnegative means are subtracted. The conditional variance is therefore at least $\min(a,d)$. The densities of the two tilted output laws relative to the original one are $2a/v,2d/v$. If $H(s)$ is their affinity and $\mathrm{TV}_s$ their total variation distance, then
$$
 v-V_i(s)\ \ge\ \tfrac v2(1-\mathrm{TV}_s)
       \ \ge\ v\,\psi(H(s)^2),\qquad
 \psi(x)=\tfrac12(1-\sqrt{1-x}).                                   \tag{20}
$$
For the second inequality apply Cauchy–Schwarz to the difference and sum of square roots. At $s_-$ we have
$$
 v(1-H(s_-)^2)\le 2v\,\mathrm{TV}_{s_-}
   =2\mathbb E|a-d|
   \le 2\sqrt{\operatorname{Var}(\mathbb E[f|f|\mid O_{i,s_-}])}
   =o(1).
$$
Here $f|f|$ means $f$ times its absolute value. It is centered by reflection and satisfies (4) because it is a unit bounded gauge-invariant reading of $Y_{jk}$. By (11), $H(s_+)^2=H(s_-)^2 W_{j,i}$. Replacing this in (20) by $W_{j,i}$ costs $o(1)$ in the lower bound uniformly even for small $v$, since $|\psi(x)-\psi(y)|\le\sqrt{|x-y|}/2$ and $0\le v\le1$. Average over the block and use the far endpoint estimate to get
$$
     v_{(j+1)k}\le v_{jk}
        \left(1-\frac1k\sum_{i\in I_j}\psi(W_{j,i})\right)+o(1).
$$
Apply the product argument of (8) and convexity of $\psi$ to obtain $v_{nk}\le (1-\psi(\overline W))^n+o(1)$ at each fixed $n$. Now (9)–(10) and (16)–(17) prove (19).

## 8. A qualitative test with no common constants in one fixed box

A stronger set of **continuum inputs** allows a weaker dynamical test. Assume the local spectral conclusion of [the one-box theorem, §1](WILSON_THRESHOLD_DENSITY.md#1-lower-bound-from-a-single-event-family), with its hypotheses on projection, rotations, reconstruction and sampling on this very extraction. Use a single prescribed open subbox of $(0,1)\times(0,1)^3$ for the theorem. Use for (16) only events supported in the spatial unit cube and the time slab $[0,2]$, invariant about time 1. We take the enlarged interval $[0,3]$ for $F$ and reflect it into $[-3,0]$ for (1). Keep some fixed positive margin at both time ends, for example by choosing the original subbox with closure in $(1/4,3/4)^4$ and reserving margins $1/8$.

**Sufficient condition.** For each family $A=(A_{P,D})$ of such events there exists an integer $R=R(A)>0$ for which
$$
       \limsup_n\liminf_P\liminf_D\overline W(A;R,n)>0.             \tag{21}
$$
The same conclusion holds if the quantity inside is replaced by $n^{-1}\sum_{j<n} h_j$ of (5). One can even choose between the two criteria separately for each family. Then the selected theory has a positive mass gap. In this formulation the conclusion is qualitative. There is **no common lower bound** required in (21). Testing only events that are fixed as the cutoff changes would not justify this statement.

**Proof.** First, for a fixed family meeting (21) the argument for (19), before any averaging over event thresholds, excludes positive spectral weight of its own difference (16) on each compact band in $(0,m_A)$ for some $m_A>0$. The exclusion is in ordered *upper* limit because the good lengths $n$ use the ordered *lower* limit in (21). Exactly the same reasoning applies to the criterion using (5).

Suppose instead that there are arbitrarily small strictly positive energies. Choose $M_\ell\downarrow0$. For each $\ell$ the one-box theorem gives a real event reading $H$ in the original subbox whose reflected spectral mass has strictly positive ordered lower limit in some compact band $K_\ell\subset(M_\ell/2,2M_\ell)$. Use a nonzero continuous nonnegative test function supported in the open interval of that theorem intersected with $(M_\ell/2,2M_\ell)$. Average $H$ over local gauge transformations. Its reflected pairings with the separated copy are unchanged. Equivalently the gauge-projected insertion is unchanged, since averaging the interior vertices is a change of integration variables with both end cuts fixed. This gives a gauge-invariant $0\le H\le1$ with the same band mass.

Using reversal about $1/2$ on $[0,1]$, split $H$ into even and odd parts. Form the two real unit bounded readings
$$
        G_1=(H_++\tau_1 H_+)/2,\qquad G_2=\partial H_- .
$$
Both are even about time 1. By (17) the band seminorm of $\partial G_2$ sees the odd part with multiplier $(1-e^{-E})^2/4$ on amplitudes. For $\partial G_1$ the corresponding multiplier on the even part is $(1-e^{-2E})/4$. Both are bounded away from zero on $K_\ell$. By the triangle inequality, at every sufficiently late mesh in the ordered sense at least one of the two normalized differences has band seminorm bounded below by a fixed positive number depending on $\ell$. Its threshold average supplies an admissible event $A^{(\ell)}_{P,D}$ with the band seminorm of (16) at least half that lower bound. The choice between the two readings and the threshold may depend on $P,D$.

Partition the countably many retained periods into disjoint infinite subsequences, one for each $\ell$. On the $\ell$-th subsequence take the family $A^{(\ell)}$, filling all unused initial entries by the empty event. This defines **one** family $A$. Its difference has strictly positive ordered upper spectral mass on every $K_\ell$. No $m_A>0$ works, a contradiction. This argument uses the outer limsup of the band mass. It does not exchange a supremum over events with a cutoff limit.

In particular if the gap fails under these inputs, one family in this fixed box must have both averages tending to zero in the sense $\lim_n\liminf_P\liminf_D$ for **every** fixed integer $R>0$. In fact the lower limit of the *sum* must tend to zero. For each band on its subsequence, (9)–(10) give $v_{nk}\ge c_\ell e^{-4M_\ell nR}$ eventually there, with $c_\ell>0$ independent of $n$. Compare simultaneously with (8) and the estimate following (20). After the two cutoffs the upper bounds on the averages there are $1-c_\ell^{1/n}e^{-4M_\ell R}$ for the first one and at most four times this for $\overline W$, since $\psi(x)\ge x/4$. Take $n$ large, then $\ell$ large. This proves the assertion. The signal strength $c_\ell$ can be arbitrarily small, so the necessary condition gives no uniform lower bound on the original variance.

## 9. Scope of the checks

From the project directory run

~~~sh
python3 -B -W error scripts/check_wilson_radial_observation.py | diff -u data/wilson_radial_observation.json -
python3 -B -W error scripts/check_wilson_radial_observation.py --lean
~~~

The first check exercises 720 two-cut updates in 60 finite periodic models, 60 separate models of the reversal and spectral filters, 18 scalar Gaussian examples and 99 exact parameter choices. The combined run checks 640 named finite deductions across 44 files in Lean 4.28.0. The [new file](UnifiedTheory/Audit/WilsonRadialObservation.lean) proves 22 finite steps, including the product estimate by induction, quadratic cancellation, spectral multipliers and the sharp coarea inequality after taking limits. It does not formalize the analytic arguments, prove the open contraction estimates or construct the physical theory. The numerical models are diagnostics only.
