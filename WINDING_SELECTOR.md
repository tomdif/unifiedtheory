# Reading a winding without locking the radii

18 December 2026 · UnifiedTheory · [Numerical tests](scripts/winding_selector.py) · [Data](data/winding_selector.json) · [Original soft model](PRIMITIVE_CLOCK_DYNAMICS.md) · [Transfer derivation](COLLECTIVE_SHAPE_MOTION.md)

**A split result.** In the original exchange, as the time step $x$ tends to zero the softest oscillator modes admit growing occupations at bounded cost. Fixed radial confinement fails even the single-ring electric calibration, after averaging all its bend labels. The exact criterion for that test is $\Gamma x/L^2\to\infty$. At $\Gamma=L^2/x$ the surviving unit-energy shift is $11/104$. There is also a different, purely local exchange. Read the first winding of the complex overlap and use its direction. Independent radial motion then separates exactly. This second model has the same limiting electric and magnetic energies at a matched clock, without the growing spring.

The price is identifiable. The new interaction uses an isotropic reference, separated active and pinned sites, a normalized direction and static bend labels. Its direction has no continuous extension through an active site of zero radius. Without the distinguished pins the loop phases telescope. This is a conditional alternative dynamics and an obstruction for the earlier one. Neither establishes which interaction occurs in nature.

## 1 · The new film and the two experiments

The other workstream released [The Geometry Behind Numbers, 9:36](https://github.com/tomdif/the-clock-with-one-button/blob/4e9797dcdb222e6a84377f6e58209eed1aa490b3/README.md). This study uses the [pinned transcript](https://github.com/tomdif/the-clock-with-one-button/blob/4e9797dcdb222e6a84377f6e58209eed1aa490b3/docs/media/geometry/Transcript.txt) and imports the film's actual Lean chain module. The earlier 19-minute edition remains a separate work.

| Part of the film | Consequence tested here |
|---|---|
| 00:30 and 01:23, order with doubling | A continuous rule on the relative angle passing the exact test has an integer winding. |
| 02:50, count meetings | Relative to the stationary button, exactly one meeting selects the two signed unit characters. |
| 06:50, two coin reports and a comparison | Two independent returns and their disagreement can generate the soft model's weight. The biased trials here are new. The film's arithmetic experiment uses fair coins and extra structure. |
| 08:49, the assumptions retained | Identifying the primitive character does not specify a coupling or a clock. We make those choices visible and test their failure modes. |

The [cross-project proof](experiments/clock_flux/AxisWinding.lean) builds on [the meeting count in Chain.lean](https://github.com/tomdif/the-clock-with-one-button/blob/4e9797dcdb222e6a84377f6e58209eed1aa490b3/chain/Chain.lean#L1414). The prior [inverse problem](PRIMITIVE_CLOCK_DYNAMICS.md) recovered a chain from normalized heat measurements. Here the direction is reversed. Use a primitive character to define what a physical contact reads.

### A two-gate measurement of the normalized share

In a disk shape $z_i=r_i e^{i\phi_i}$ write $\varphi=\phi_i-\phi_j$, $p=r_i r_j$, $u=p^2$. The [Gaussian clock](SHAPE_CLOCK_CONNECTION.md) in the radial frame has response

$$
 hU=\frac{\sqrt{(1-r_i^2)(1-r_j^2)}}{1-p e^{i\varphi}} .
$$

Each pass through the following auxiliary device applies two real plane rotations with first columns $(r_i,\sqrt{1-r_i^2})$ and $(r_j,\sqrt{1-r_j^2})$. The continuing port goes to the next gate. Feed a fresh empty port into each gate and retain distinct exit records. A completed pass gives a phase $e^{i\varphi}$. For one incident excitation the two exit amplitudes after exactly $n$ returns are

$$
 (p e^{i\varphi})^n e,\qquad e=(\sqrt{1-r_i^2},r_i\sqrt{1-r_j^2}),\qquad
 \|e\|^2=1-u .
$$

The record law is $(1-u)u^n$. The sum of exit probabilities through bins 0 and 1 plus the unresolved tail $u^2$ is exactly one. Hence two passes suffice to count the one-return event with probability $u(1-u)$. There is no discarded failure probability or division by a small success rate. This requires preparing the two rotations or an equivalent device. It does not make the original Gaussian overlap itself a deterministic gate.

The vector-valued Fourier series of the temporal bins is $e/(1-p e^{i\varphi})$. Its fixed unit exit vector times the normalized scalar response gives the same series. This identifies the normalized angular power as an unconditional count statistic. Coherently producing the scalar waveform in one spatial port would require aligning that exit vector. The counting measurement alone supplies no phase.

### Turning the two trials into a reversible weight

Independently record whether a pass completes on each of two probes. With success probability $u$ their disagreement has probability $d=2u(1-u)$. Give agreement a thermal factor $\tau$ and disagreement factor one, $0\le\tau<1$. For an annealed collection of pairs with activity $\zeta$, sum over pair counts. The local partition sum is

$$
 \sum_{m\ge0}\frac{\zeta^m}{m!}\,[\tau+(1-\tau)d]^m
 =e^{\zeta(1+\tau)/2}\exp[-2\zeta(1-\tau)(u-1/2)^2].
 \tag{1}
$$

Two independently populated edges give the previous radial weight with $\Gamma=2\zeta(1-\tau)$ after removing a constant. The same law follows from a Poisson expectation up to a constant independent of the radii. A reversible slow dynamics with this marginal reproduces the soft law in the previous study. Static marginalization does not derive its kinetic operator.

This gives a resource interpretation. At fixed agreement penalty, increasing the strength requires increasing pair activity. Shared outcomes from the same trial would never disagree. A small mismatch $u$ versus $u+d_0$ shifts the peak to $(1-d_0)/2$. The sign of the interaction is also essential. If $\tau=1$ the selection vanishes, and favoring agreement pushes outward from the target. The film grants none of these thermodynamic choices.

## 2 · How stiff must the earlier model be?

This section keeps the original hopping rule. It strengthens the [single defective bend test](COLLECTIVE_SHAPE_MOTION.md) by including thermally moving products on **every** cell and integrating the independent, initially uniform bends. We use the [soft dynamics, equations (2) through (8)](PRIMITIVE_CLOCK_DYNAMICS.md). The lower and upper statements refer to the same single-ring observable.

### The diagnostic

One ring has $L=32N$ sites, $L/4$ cells, auxiliary inverse temperature and oscillator frequency one. At each cell use the previous bounded coordinates $b=r_B$, $u=r_A^2b^2$, $v=r_C^2b^2$ with $.76<b<.96$, $.25<u,v<.5625$. The scalar operator $G$ is the sum of independent unit-mobility cell operators. In each cell use the reversible weight $\exp[-\Gamma((u-1/2)^2+(v-1/2)^2)]$, the previous bounded scalar overlap potential, Dirichlet ends in $b$ and reflecting transverse faces. The arclength Jacobian and kinetic matrix have uniform positive bounds on this fixed box. Shapes move radially and the frame-following derivative is retained.

Let $\theta$ be a controllable external twist. In each bend configuration remove the **static center phase** at $u=v=1/2$ with an external reference independent of the moving coordinates. Insert the external twist uniformly on the hops. Let $Z(\theta)$ be the trace of the coupled ring and geometry integrated over all bend labels. Equivalently, this tests the response relative to each configuration's calibrated center using a reference readout. It does not measure the distribution of the uncorrected sum of random bends. The dimensionless test energy is $-\log|\lambda_1|/x$ where

$$
 \lambda_n=\frac{\int e^{in\theta}Z(\theta)\,d\theta}{\int Z(\theta)\,d\theta},\quad
 x=2g^2(10/13)^{8N},\quad
 J=1/[2\cosh(\alpha/L)],\quad \alpha=-\log(1-g\sqrt x).
$$

Each one-particle matrix has diagonal 1 and nearest-neighbor hopping magnitude $J$. Both circular hands are present. The twist relative to the center adds the phase differences of the two mobile edges in each cell. Reversing all bends and $\theta$ conjugates the hoppings, so $Z$ is even.

**Result.** Set $D=1+\Gamma$. Constants below are independent of $L,\Gamma,\theta$ for sufficiently large $L$.

$$
 1-|\lambda_1|\ \ge\ \frac{c}{D L^2}.
 \tag{2}
$$

Hence if $xDL^2\to0$ the unit test energy diverges. In the other direction, if $L^2/(\Gamma x)\to0$, the fixed-flux energies tend to $g^2 n^2/2$ for each fixed $n$. The sharper estimate (2c) below closes the gap. For convergence of the unit test energy to $g^2/2$ the condition $L^2/(\Gamma x)\to0$ is both necessary and sufficient. For $\Gamma=x^{-a}$ the test fails for $a\le1$ and passes for $a>1$. At $\Gamma=1/x$ its energy grows as $(11/104)L^2$. At $\Gamma=cL^2/x$ for fixed $c>0$ the unit energy tends to $g^2/2+11/(104c)$.

To see necessity along any sequence, take a subsequence on which $L^2/(\Gamma x)$ stays bounded below. Below $\Gamma=1/(xL^3)$ use (2). Above that cutoff use (2c) and take a further subsequence on which the ratio has a positive finite or infinite limit. The sufficient rate for the previous **many-face** comparison was $L^2/(\Gamma x^2)\to0$. Sharpening the single-ring requirement does not automatically sharpen that theorem.

### Proof of the obstruction

**A coordinate that moves the twist.** Call a configuration good when some bend satisfies $|\sin\lambda|\ge\eta$, with a small constant $\eta>0$ fixed below. Holding all other coordinates fixed, the contribution of its first active edge is
$$
 \phi(u)=-\arg(1-\sqrt u\,e^{i\lambda}),\qquad
 \phi'(u)=\frac{\sin\lambda}{2\sqrt u\,|1-\sqrt u\,e^{i\lambda}|^2}.
$$
A change of orientation may negate it. It is monotone, its absolute derivative is bounded below by $c\eta$, and its image has length less than $\pi$. Therefore for any fixed remaining twist the set at circular distance below $r$ from zero has $u$-length at most $C r/\eta$ for small $r$.

**Localization costs kinetic energy.** On one slice in $u$ take a normalized vector-valued wavefunction $f$ with conditional volume $J_0(u)e^{-\Gamma y^2}du$, $y=u-1/2$. The Jacobian $J_0$ has fixed positive upper and lower bounds. A constant in the measure may be absorbed in $f$. Write $K$ for its weighted squared derivative norm. With $\psi=e^{-\Gamma y^2/2}f$, $K$ controls the unweighted integral of $|\psi'+\Gamma y\psi|^2$ from below. Integrating the cross term yields
$$
 \int |\psi'|^2\le C K+\Gamma\int|\psi|^2
$$
because the boundary term $\Gamma[y|\psi|^2]$ is nonnegative at the two ends together. This uses the form domain and imposes no spurious Dirichlet conditions on $u$. The one-dimensional density bound follows by starting at a point of at most average squared norm, integrating its derivative and applying Cauchy–Schwarz. Thus
$$
 \sup_u J_0|\psi|^2\le C\sqrt{D+K}.
$$
Choose $r=c\eta/\sqrt{D+K}$ with a sufficiently small constant. At least half the mass on the slice lies outside the small-twist set. Therefore the mean squared circular distance is at least $c\eta^2/(D+K)$.

**All occupations.** In total oscillator number $m$ the pointwise ring operator is bounded below by $c\,m\,\operatorname{dist}(\theta+\Phi,2\pi\mathbb Z)^2/L^2$, where $\Phi$ is the sum of the residual angles. This uses the one-particle minimum without differentiating a moving eigenbasis. Combine the preceding bound with ellipticity of the full scalar gradient form. For a normalized conditional slice the combined cost bounds
$$
 c\left[K+\frac{m\eta^2/L^2}{D+K}\right]
 \ \ge\ c_\eta\min\left(\frac{m}{D L^2},\frac{\sqrt m}{L}\right).
 \tag{3}
$$
For example split into $K\le D$ and $K>D$ and use the arithmetic-geometric mean in the second case. The right side no longer depends on the slice. Integrating all the conditional norms proves (3) as a sector lower bound. The scalar potential is nonnegative.

**Trace count, including rare nearly collinear bends.** Uniformly in the labels, the scalar trace of a cell at inverse temperature $1/2$ is bounded above and the one at 1 is bounded below. The weighted comparison and one-dimensional eigenvalue bound in [the preceding soft study](PRIMITIVE_CLOCK_DYNAMICS.md) prove these estimates for $\Gamma\ge1$. For $0\le\Gamma\le1$ all the weights compare with a fixed flat volume. The oscillator vacuum thus gives the integrated lower bound $Z(\theta)\ge e^{-C L}$.

We need two upper estimates for the frozen ring at inverse temperature $1/2$. Its trace is at most $e^{C L}$ and the trace with a factor $m$ is at most $e^{C' L}$. For the first estimate use $1-e^{-\epsilon/2}\ge c\epsilon$ on the bounded one-particle spectrum. At one hand the product of all frequencies is
$$
 2^{1-L}\frac{\cosh\alpha-\cos\vartheta}{\cosh(\alpha/L)^L}
 \ge c\,2^{-L}x
$$
at any twist $\vartheta$. This follows from multiplying the roots of unity. Since $\log(1/x)=O(L)$ the bound follows. For the second use the minimum frequency $\ge c x/L^2$ to bound the mean number by $C L^3/x$. Apply [Golden–Thompson for form sums](https://arxiv.org/pdf/1109.5889#page=5) in each number sector and sum. These same exponential upper bounds, with enlarged constants, apply to the full coupled trace at inverse temperature $1/2$. The scalar heat diagonal is multiplied by the frozen trace at that shape. No commuting approximation is used. The first moment at temperature parameter 1 is bounded by that at parameter $1/2$ since the Hamiltonian is nonnegative.

All bends bad has initial measure $(2\arcsin\eta/\pi)^{L/4}$. Choose $\eta$ so small that this times the preceding uniform first-moment upper bound, divided by the vacuum lower bound, tends to zero exponentially. This takes care of the bias induced by thermal weighting. For good configurations and $m\ge A^2 D L^4$, both terms of the minimum in (3) are at least $A L$ for $A\ge1$. Keep half the exponential for the trace estimate and use the other half to suppress this tail by $e^{-c_\eta A L/2}$. Choose $A$ large enough. Below the cutoff use the normalized probability bound one. We have proved
$$
 \sup_\theta \langle m\rangle_\theta\le C D L^4.
 \tag{4}
$$

**Converting occupation to electric energy.** At a maximum $\theta_*$ of $Z$, the Gibbs trial state there, including its bend probabilities, gives
$$
 Z(\theta_*+s)/Z(\theta_*)\ge \exp[-J s^2\langle m\rangle_*/L^2].
$$
One can apply the variational inequality at each bend then Jensen-average. The linear coefficient vanishes by the two signs of an infinitesimal shift at a maximum. The second derivative of the Hamiltonian has sector norm at most $2Jm/L^2$ from uniform twist insertion. The normalized angular density is consequently bounded by $M=C(1+\sqrt{\langle m\rangle_*}/L)$. No arc of radius $1/(4M)$ can contain more than half the measure. Center that arc on the argument of the first moment and use $1-\cos s\ge2s^2/\pi^2$ on the complementary principal arc. Equation (4) now proves (2). A zero first moment already has unit loss.

### Proof of the sufficient side for this test

At each fixed label choice compare with the frozen **centered** ring at $\theta$ times the actual scalar traces. The upper and lower log errors from [§5 of the soft calculation](PRIMITIVE_CLOCK_DYNAMICS.md) are $O(L^2/(\Gamma x)+Le^{-L})$, uniformly in the labels and the external angle. Centering makes the reference ring the same for every bend. If this bound is $o(1)$ the positive integral of $1-\cos(n\theta)$ against the weight and its denominator both have relative errors $o(1)$. Evenness removes the sine term. The reference coefficient is $e^{-|n|\alpha}(1+|n|\tanh\alpha)+O(Le^{-L})$, giving the stated limit. Only the positive loss needed comparison here, in contrast to controlling an entire interacting time strip.

The [script](scripts/winding_selector.py) includes a separate one-coordinate diagnostic for the crossover in (3). It discretizes the reversible gradient in $u$ plus $B|\phi(u)-\phi(1/2)|^2$ at $\lambda=\pi/3$. At $B=10^8$ the lowest values are about 7722.1, 6787.6 and 297.8 for strengths 1, 1000 and 100000. The flat linearized whole-line comparison is $\sqrt{\Gamma^2+B\phi'(1/2)^2}-\Gamma$. This is a local scale test. The full occupation bound is a written proof.

### Closing the gap by keeping the local current

It is important to average the **Hamiltonian** with control of the noncommuting terms. Freezing the shapes, taking a ring determinant and then averaging the random net angle can miss the cost below. Write $R_L=L^2/(\Gamma x)$ in this subsection. Assume $\Gamma\ge1/(xL^3)$, so $0<R_L\le L^5$. This wide range includes all finite nonzero crossover values and $\Gamma=1/x$. The complementary range is already covered by (2).

**Uniform comparison.** Fix all bend labels and the external angle. Use $F_0$ for the centered ring Hamiltonian and $F$ for the mobile one. Write $\mathcal N$ for total number. Define
$$
 S(\lambda)=\phi'(1/2)^2=\frac{\sin^2\lambda}{2(3/2-\sqrt2\cos\lambda)^2},\qquad
 D_\lambda=\frac1L\sum_{\text{mobile hops }e} S(\lambda_e),\qquad
 \Delta_\lambda=\frac{J}{2\Gamma}D_\lambda .
$$
Each cell has two mobile hops, so $D_\lambda$ is **half** the cell average of $S$. We will show that the true fixed-label trace has relative error $o(1)$, uniformly in all labels and $\theta$, compared with
$$
 (\operatorname{Tr}e^{-G})\,\operatorname{Tr}\exp[-F_0-\Delta_\lambda\mathcal N].
 \tag{2b}
$$
Here $G$ includes the actual scalar overlap potential. The new term raises the diagonal energy at every site. It is independent of the sign chosen for either circular hand.

**Form estimate before tracing.** First take total number $m\le L^4/x$. Then $m/\Gamma\le L^7$. For a normalized vector $f$ of the geometry and this number sector let $K$ be its scalar kinetic form and $E=\langle F_0\rangle_f$. A fixed polynomial in $L$ multiplying $\Gamma^{-1/2}$ goes to zero exponentially. In the following estimates $P(L)$ denotes such a polynomial factor, allowed to grow by a fixed power at each step.

At one hop and hand absorb the fixed phase into the annihilator $a$ at the departing site, and call the arriving annihilator $b$. Set
$$
 h=(b-a)^*(b-a),\quad A=b^*a+a^*b=N_i+N_j-h,\quad
 B=i(a^*b-b^*a).
$$
The perturbation is $J[(1-\cos d)A+\sin d\,B]$ for residual phase $d=\pm(\phi(u)-\phi(1/2))$. We have $F_0=(1-2J)m+J\sum h$, $\|A\|\le2m$ and
$$
 \|B f\|\le C\sqrt m\,\sqrt{1+E}.
$$
Indeed write $B/i=a^*(b-a)-(b^*-a^*)a$. For the second term commute the annihilators and use $[b-a,(b-a)^*]=2$. Its squared norm is $\|a(b-a)f\|^2+2\|af\|^2$. The bound also applies with either hand and either orientation.

For fixed other coordinates write $y=u-1/2$ and $w=J_0(y)e^{-\Gamma y^2}$ for the conditional volume. The Jacobian and its first two derivatives are bounded, with a positive lower bound for the Jacobian. Use bars for conditional volume means. Gaussian integration and Taylor expansion give uniformly
$$
 \overline{\sin d}=O(\Gamma^{-1}),\qquad
 \overline{1-\cos d}=S(\lambda)/(4\Gamma)+O(\Gamma^{-3/2}).
$$
In fact $\bar y=O(\Gamma^{-1})$, $\overline{y^2}=1/(2\Gamma)+O(\Gamma^{-3/2})$ and the absolute third moment is $O(\Gamma^{-3/2})$. Both endpoints stay a fixed distance from the center.

To control correlations with the oscillator vector itself, for $q=\sin d$ or $1-\cos d$ put
$$
 H_q(y)=w(y)^{-1}\int_{y_-}^y (q(t)-\bar q)w(t)\,dt .
$$
The primitive times $w$ vanishes at both ends. Its bounds are
$$
 |H_{\sin d}|\le C/\Gamma,\qquad
 |H_{1-\cos d}|\le C(|y|+\Gamma^{-1/2})/\Gamma.
$$
For $y\ge0$ integrate from the right instead and for $y\le0$ from the left. After dividing by $e^{-\Gamma y^2}$ these follow by integrating the Gaussian tails of $|t|+\Gamma^{-1/2}$ and $t^2+\Gamma^{-1}$ respectively. In the latter integral use integration by parts once on $t^2$. Also
$$
 \|yf\|\le C(\Gamma^{-1/2}+\Gamma^{-1}\sqrt K).
$$
For this inequality integrate the derivative of $y e^{-\Gamma y^2}$ against $|f|^2$ on each slice, drop the favorable boundary term and use the uniform volume and metric comparison before summing.

Integrate $(q-\bar q)\langle f,T f\rangle$ by parts with the primitive, for $T=B,A$ respectively. The derivative acts on the two copies of $f$. The bounds on the resulting absolute contributions per hop, with the uniformly bounded $J$ absorbed, are
$$
 \frac{C\sqrt m}{\Gamma}\sqrt{K(1+E)},\qquad
 \frac{Cm}{\Gamma}\sqrt K(\Gamma^{-1/2}+\Gamma^{-1}\sqrt K).
$$
In the cosine case $A$ commutes with multiplication by $y$. The mean sine contributes at most $C\sqrt{m(1+E)}/\Gamma$ and the mean cosine remainder costs $Cm/\Gamma^{3/2}$. These estimates hold first on smooth form vectors, then by density. All errors together are at most $P(L)\Gamma^{-1/2}(1+K+E)$.

In the surviving term $J\sum S A/(4\Gamma)$ the $-h$ part costs $O(E/\Gamma)$. For each hand let $t_i=\|a_i f\|$ and $m_\sigma=\sum_i t_i^2$. Along the ring $\sum_i(t_i-t_{i+1})^2\le E/J$ by the reverse triangle inequality, even with twist. Hence
$$
 |t_i^2-m_\sigma/L|\le 2\sqrt m\,\sqrt{LE/J}.
$$
Replacing both endpoint occupations by $m_\sigma/L$ and summing therefore costs at most another $P(L)\Gamma^{-1/2}(1+E)$. The main term is exactly $\Delta_\lambda m$. Thus, in all the retained sectors, with $\epsilon=P(L)/\sqrt\Gamma$,
$$
 |\langle F-F_0-\Delta_\lambda\mathcal N\rangle_f|
 \le\epsilon(1+\langle G+F_0+\Delta_\lambda\mathcal N\rangle_f).
$$

**Thermal tails and determinant.** The min-max principle sandwiches the retained heat trace between the product-model traces at inverse temperatures $1\pm\epsilon$, with factors $e^{\mp\epsilon}$ at the corresponding bounds. The log derivative of the full comparison trace in this range is $O(L)$ by the uniform scalar moments and the bound $t/(e^{\beta t}-1)\le1/\beta$ per oscillator mode. For either model every sector has energy at least $c x m/L^2$. Beyond the cutoff this is at least $cL^2$. Keeping part of the exponential for the half-temperature trace as above, the omitted tails are at most $e^{-c'L^2+CL}$ even after comparison with the vacuum. This proves (2b).

The comparison ring has $\cosh(\alpha_\lambda/L)=\cosh(\alpha/L)+\Delta_\lambda/(2J)$. In particular
$$
 \alpha_\lambda^2=\alpha^2+\frac{L^2}{2\Gamma}D_\lambda+
 O\!\left(\frac{(\alpha^2+L^2/\Gamma)^2}{L^2}\right).
$$
All these angles tend to zero uniformly. The same [determinant proof](SHAPE_OSCILLATOR_EXCHANGE.md) works with diagonal $1+\Delta_\lambda$. In the analytic remainder the real part of the energy symbol increases by $\Delta_\lambda=o(1)$ and the imaginary bound is unchanged. The uniform $O(Le^{-L})$ normalized error is $o(x)$. At fixed $n\ne0$ the normalized loss of this ring is therefore $n^2\alpha_\lambda^2/2+o(x+L^2/\Gamma)$.

**Which bends survive the trace?** By [the signed scalar comparison](PRIMITIVE_CLOCK_DYNAMICS.md) the product of the scalar traces is, up to a label-independent constant and relative $e^{O(L/\Gamma)}$, the product law with one-cell density proportional to $D_k(\lambda)^{-3}$, where $k=1/\sqrt2$ and $D_k=1-2k\cos\lambda+k^2$. The oscillator normalization still weights this law. Its ratio to the unshifted oscillator trace is at most one and at least
$$
 c(1+R_L)^{-2}
$$
uniformly, including before integration in $\theta$. Indeed the two singular determinants give the square of
$(\cosh\alpha-\cos\theta)/(\cosh\alpha_\lambda-\cos\theta)$. The smooth remainder varies by $O(L\Delta_\lambda)$ in the log since its derivative is bounded at energy zero. The lower bound follows using $\alpha^2\asymp x$. The loss of mass is at most polynomial in $L$, whereas each fixed deviation of the bounded empirical mean of $S$ has exponentially small product probability. For the latter, apply the exponential Markov inequality at a sufficiently small fixed parameter to each sign, using the centered one-cell moment generating function $1+O(t^2)$. Thus its mean under the actual comparison weight has the same limit.

Use normalized circle integrals $Z_j=\int D_k^{-j}$. Binomial expansion gives $Z_3=104$ and $Z_4=(1+9k^2+9k^4+k^6)/(1-k^2)^7=1008$. Integrating $(\sin\lambda\,D_k^{-4})'$ gives
$$
 \int\sin^2\lambda\,D_k^{-5}
 =\frac{(1+k^2)Z_4-Z_3}{16k^2}=176.
$$
Consequently the mean of $S$ tends to $176/(2\cdot104)=11/13$ and that of $D_\lambda$ tends to $11/26$.

Finally (2b) compares positive weights with uniform relative error $o(1)$. Integrate them against both $1$ and $1-\cos n\theta$, which are nonnegative. Evenness kills the sine term. The normalized loss tends to zero. Applying $-\log(1-t)=t+O(t^2)$ to this loss gives
$$
 \boxed{\displaystyle
 -\frac{\log|\lambda_n|}{x}
 =n^2\left(\frac{g^2}{2}+\frac{11}{104}\frac{L^2}{\Gamma x}\right)
 +o\!\left(1+\frac{L^2}{\Gamma x}\right)}
 \qquad (\Gamma\ge1/(xL^3)).
 \tag{2c}
$$
The factor $11/104$ uses the two mobile hops per four-site cell, the variance of this Gaussian, and the scalar overlap exponent three. It depends on the model. Neither an instantaneous readout of the uncentered ring nor a strip of shared moving faces was analyzed by this argument.

**Numerical checks on (2c).** The [program](scripts/winding_selector.py) integrates the angular law on 128 and 512 points. Independently it uses the previous [three-coordinate Ritz assembly](scripts/primitive_clock_dynamics.py) in the one-particle sector with four sites, $J=.45$ and zero centered twist. At a fixed bend the leading ground-energy lift is $J S/(4\Gamma)$. For this fixed-cell check the scalar ground state has transverse second moment $1/(2\Gamma)+o(1/\Gamma)$ by the same integration by parts with $K=O(1)$. The reference uniform particle has zero mean current and density $1/4$. To control second order, the mean-subtracted sine couples this state to a form vector with matrix element at most $C/\Gamma$ times the vector's form norm by the primitive estimate. The cosine fluctuation is smaller, and the remaining mean terms are $O(1/\Gamma)$. The unperturbed ground state has a uniform gap by the [scalar low-level limit](PRIMITIVE_CLOCK_DYNAMICS.md) and the four-site hopping spectrum. Splitting off that ground vector and absorbing the cross term into half this gap in form norm costs $O(1/\Gamma^2)$. This yields the stated leading lift. The computation isolates the lowest eigenvalue by a Schur complement. Over two basis sizes and bends $\pi/3,\pi/2$, the measured-to-predicted ratio ranges from 0.998765 to 0.998923 at $\Gamma=10^4$ and 0.999985 to 0.999987 at $10^6$.

A separate finite-sample calculation tests the **leading mixture**. Put $W=g^2+R_L\overline S/4$ with $\overline S$ the sample mean over $L/4$ independent cells. Integrating the leading squared determinant over angle supplies a factor proportional to $W^{-3/2}$, by rescaling a squared Lorentzian. The leading unit energy after weighting is $\mathbb E[W^{-1/2}]/(2\mathbb E[W^{-3/2}])$. The program factors the Laplace integrals for these inverse powers into one-cell expectations. At $g=.83$, $R_L=1$, $N=4096$ it gives 0.45021847 against a limit of 0.45021923. With $\Gamma=1/x$ the same calculation divided by $L^2$ gives 0.10576601 against 0.10576923. These two checks probe different steps of the proof. Neither directly simulates the full unbounded many-particle problem.

## 3 · A different exchange reads the winding direction

The alternative below requires no return counter in its Hamiltonian. It uses the direction of a coefficient whose magnitude can change. The interaction is specified from local matrices, so it can be tested without using the angle as an input to the laboratory Hessians.

### Identify the character

For an active pair scan an auxiliary angle $\chi$ relative to its physical azimuth difference $\varphi$. Fourier coefficient one of $hU(\varphi+\chi)$ in $\chi$ is
$$
 \sqrt{(1-r_i^2)(1-r_j^2)}\,r_i r_j\,e^{i(\phi_i-\phi_j)} .
$$
Its direction exists for nonzero radii. Independently, impose a continuous dependence only on the relative angle, exact compatibility with doubling and the one-meeting rule relative to the stationary button. The [film theorem](https://github.com/tomdif/the-clock-with-one-button/blob/4e9797dcdb222e6a84377f6e58209eed1aa490b3/chain/Chain.lean#L1396) and [new bridge](experiments/clock_flux/AxisWinding.lean) then allow exactly $e^{\pm i(\phi_i-\phi_j)}$. The sign amounts to choosing orientation. The one-winding coefficient supplies the positive choice. These assumptions classify a readout. They do not require that it carry the hopping energy.

### Build it in laboratory coordinates

Use the reference shape $I$, determinant-one symmetric positive shape $S_i$ and its positive square root $E_i=(I+S_i)/\sqrt{\operatorname{tr} S_i+2}$. Define
$$
 C_i=(S_i-I)(S_i+I)^{-1}
 =\begin{pmatrix}-\Re z_i&-\Im z_i\\-\Im z_i&\Re z_i\end{pmatrix},
 \qquad P_i=C_i/\sqrt{\operatorname{tr}(C_i^2)/2}.
$$
The matrix identity follows by the [disk to half-plane conversion](SHAPE_CLOCK_CONNECTION.md). For a nonzero radius $P_i$ acts on the real plane, identified with the complex numbers, by $q\mapsto-e^{i\phi_i}\bar q$. It records a principal axis without choosing an arrow on it. On an active hop from $i$ to $j$ take $R_{ji}=P_iP_j$. This is exactly rotation by $\phi_i-\phi_j$. On links incident to an isotropic pin set $R_{ji}=I$. Reverse edges use the transpose.

Use the real exchange
$$
 y_j^\top X_{ji} y_i+\pi_j^\top X_{ji}^{-T}\pi_i,\qquad
 X_{ji}=E_j^\top R_{ji} E_i .
 \tag{5}
$$
Here $\pi$ is the momentum. In local normalized coordinates $Q_i=E_i y_i,\ \Pi_i=E_i^{-T}\pi_i$ both blocks equal $R_{ji}$. Thus the hopping conserves number with both circular hands and the phase just derived. The inverse transpose is essential because $X_{ji}$ need not be symmetric. This replaces the [old midpoint tensor](SHAPE_OSCILLATOR_EXCHANGE.md). It does not follow by simply renaming the frame in that interaction.

### The cancellation that almost kills the construction

A closed loop made solely of active vertices has product one by telescoping. Even a complete choice of artificial angles for the pins would give one if the same difference rule were used through them. Instead each pinned cell is
$$
 0\longrightarrow r_A e^{i\lambda}\longrightarrow r_B
 \longrightarrow r_C e^{-i\lambda}\longrightarrow 0 .
$$
The two interior turns add and the pin hops contribute zero. The measured phase is $e^{2i\lambda}$, independent of **all three** moving radii. A constant phase on entering a pin and its inverse on exiting would cancel as well. This is a graph with a specified orientation reset at an undefined axis. It is not a smooth connection on the whole disk. Approaching zero along opposite rays gives opposite normalized matrices. More generally a nonzero winding on each active circle cannot extend continuously to its disk as a unit phase. The annular separation from the pins is substantive.

In the numerical comparison varying $r_A$ from 0.72 to 0.86 with $r_B=0.78,r_C=0.80,\lambda=\pi/3$ changed the old angle from 1.260424 to 1.384138 radians. The new angle stayed at 2.094395. On 384 random active triples, the no-pin loop missed identity by at most $3.1\,10^{-15}$. The 36 independent laboratory Hessian tests on 4, 8, 12 and 20 sites had spectral error below $1.1\,10^{-13}$.

### Two readings with an unknown zero

This is a direct reuse of the [original film's two-point obstruction](CLOCK_FILM_UNIFIEDTHEORY.md). There the separation went from $93.32336^\circ$ to $86.67664^\circ$ and the sharp rigid error was $3.32336^\circ$. Here we apply the same triangle inequality to the **pair of readouts**, with different angles.

Set $\lambda=\pi/3$, $r_B=.78$, $r_C=.80$, and use only the two endpoint settings $r_A=.72,.86$. The short-arc separation of the two outputs is zero for the winding contact. For the earlier exchange it is
$$
 d_*=\arg\frac{1-(.72)(.78)e^{i\pi/3}}{1-(.86)(.78)e^{i\pi/3}}
 \simeq 7.08828128^\circ.
$$
The second active hop cancels in the difference. An unknown common offset or reversal of angular orientation preserves both separations. Any rigid alignment of a constant readout must miss at least one of the old readings by $d_*/2=3.54414064^\circ$. Placing it at the midpoint attains this, even on the entire interval since the old angle is monotone there.

Now let each measurement have bounded circular error $\epsilon$ and denote the observed separation by $d$. The two models allow $d\le 2\epsilon$ and $|d-d_*|\le 2\epsilon$ respectively. These sets are disjoint for
$$
 \epsilon<d_*/4\simeq1.77207032^\circ .
$$
With one-degree errors the constant prediction gives at most $2^\circ$, and the former rule at least $5.08828^\circ$. A reading in the intervening gap would challenge both models under that error assumption. At equality in the quarter-separation bound the predictions touch. Center both pairs at zero, put the old ideal outputs at $\pm d_*/2$, and take observed readings $\pm d_*/4$. Both fits have the same allowed error. No universal decision based on the two readings survives that boundary. This guarantee assumes the radii and bend are controlled and any offset is common. The film's independent stability theorem does not supply an instrument precision.

## 4 · Free radial kinetics, a nonuniform bend law and the magnetic term

The three radii now range **independently** over $[.72s,.86s]$. Use the unit Neumann Laplacian in their arclengths $2\operatorname{atanh} r$, no penalty $\Gamma V$ and the original scalar cost $-3\log\prod h$. This changes the domain and boundary conditions from §2. The phase separation holds on either domain. The new box tests a product geometry with no imposed coordination. The scalar potential still correlates its radii.

Keep each bend static during an auxiliary trace and integrate initially uniform bends afterwards. Write $p_1=r_A r_B,\ p_2=r_B r_C$, $D_p(\lambda)=1-2p\cos\lambda+p^2$. The scalar operator $G_\lambda$ contains the potential
$$
 -3\sum_{i=A,B,C}\log(1-r_i^2)
 +\tfrac32\sum_{j=1}^2\log D_{p_j}(\lambda).
$$
All radial components of the frame connection vanish. By (5) the oscillator operator in this prescription is independent of the moving coordinates, including when a cell is shared between faces. Thus its heat trace factors **exactly at all occupations**. The remaining scalar density is proportional to $Z(\lambda)=\operatorname{Tr} e^{-G_\lambda}$. Count it once per spacetime cell. Set
$$
 c_m=\frac{\int_0^{2\pi} Z(\lambda)\cos(2m\lambda)\,d\lambda}
 {\int_0^{2\pi} Z(\lambda)\,d\lambda},\qquad \rho=c_1.
 \tag{6}
$$
The two in the cosine comes from the two active hops. The effective link phase itself is the integrated variable $2\lambda$ modulo $2\pi$. The oscillator still couples with unit charge to that phase.

### The first harmonic is strictly largest

The reflecting heat loop representation expresses $Z$ as a positive mixture of angular factors
$$
 B(\lambda)=\exp\left[-\tfrac32\sum_{j=1}^2\int_0^1\log D_{p_j(t)}(\lambda)\,dt\right].
$$
For example expand the bounded potential in the heat semigroup by its time-ordered series. Products of the positive Neumann heat kernels around the trace give the joint densities at ordered times of reflecting heat loops. Summing the ordered series yields the exponential, with the radial-only potential absorbed in the positive measure. The compact annulus uniformly bounds all potentials in this argument.

Each $B$ is a positive power series in $\cos\lambda$ with strictly positive coefficients. To see this, factor $1+p^2$ out of $D_p$ and expand $-\log(1-[2p/(1+p^2)]\cos\lambda)$. The expansion is uniformly convergent since $p$ is bounded below one. The coefficient at frequency $2m$ in $\cos^{2j}\lambda$ is $2^{-2j}\binom{2j}{j-m}$ for $j\ge m$, zero otherwise. Odd powers do not contribute. Thus $1>c_1>c_2>\cdots>0$. The coefficients are absolutely summable, by summing the nonnegative Fourier series at zero.

### An exact calibration bracket

For constant products $p_j=p$, the factor is $D_p^{-3}$. The zeroth and second Fourier coefficients are $(1+4w+w^2)/(1-w)^5$ and $6w/(1-w)^5$ with $w=p^2$, by expanding the two binomial series. Define $F(w)=6w/(1+4w+w^2)$. For the actual quantum trace,
$$
 F((.72s)^4)\le \rho(s)\le F((.86s)^4).
 \tag{7}
$$

Here is a proof that handles moving products. Up to constants the log of each loop factor is $\sum_{n\ge1} a_n\cos n\lambda$ with $a_n=(3/n)\sum_j\int p_j^n$. These coefficients are nonnegative and ordered between the two constant-product cases. The normalized expectation of $\cos k\lambda$ increases in each $a_n$. Its derivative is the covariance with $\cos n\lambda$. Double the angle variable into independent copies $\lambda,\lambda'$ and use $(\lambda,\lambda')=(x+y,x-y)$, a surjective torus map preserving normalized Haar measure. The product of differences of cosines in the covariance becomes $4\sin kx\sin nx\sin ky\sin ny$. Expand the weight $\exp(2\sum a_j\cos jx\cos jy)$. Each term factors into a nonnegative coefficient times the square of the same real integral in $x$ and $y$. Uniform convergence justifies the expansion. This is the duplication argument behind [Ginibre correlation inequalities](https://inspirehep.net/files/f479819b4acf4d7edb9ac3555123c0d7#page=13). Bound each normalized loop, then average with its positive normalizing mass. This proves (7).

In particular at $s=1$ a looser bound is $8/11<\rho<864/913$. The upper bound at $s=.80$ lies below $10/13$, and the lower bound at $s=1.03$ lies above it. Continuity follows by scaling each arclength interval to a common unit interval. The kinetic coefficient and bounded potential vary continuously and the ordered eigenvalues have a common summable heat majorant by comparison with the box Laplacian. At least one fixed $s_*$ therefore gives $\rho(s_*)=10/13$, exactly matching the original calibration. The argument needs no uniqueness claim.

### The fixed graph limit

Use the [square transfer and its energy convention, §3](COLLECTIVE_SHAPE_MOTION.md) on a fixed finite simple bipartite spatial graph with edge set $E$. Include all simple four-cycles $P_4$. Use oscillator rings only on temporal faces, once per face. A spacetime link carries $2N$ independent cells and its phase is shared by all incident faces. Its scalar weight is used once. Put
$$
 b_m=c_{|m|}^{2N},\qquad \delta=\rho^{2N},\qquad
 x=2g^2\delta^4,\qquad L=32N,\qquad \alpha=-\log(1-g\sqrt x).
$$
Take $J$ as in §2 with this $\alpha$. This works with $s=1$ on its own clock, or at $s_*$ on the previous clock. More generally it works on the interval of (7) with $.8\le s\le1.03$. Indeed $\rho>e^{-4}$ there, so $Le^{-L}=o(x)$. The temporal coefficient obeys $\mu_n=e^{-|n|\alpha}(1+|n|\tanh\alpha)+O(Le^{-L})$ uniformly by the [two-hand ring estimate](SHAPE_OSCILLATOR_EXCHANGE.md). It gives the same fixed-flux electric generator as before. For the spatial and vertex factors the tail bound needed at leading order is simply
$$
 \sum_{m\ge2}b_m\le c_2^{2N-1}\sum_{m\ge2}c_m=o(\delta).
$$
In particular the stronger tail estimates used to identify a subleading six-edge correction in the earlier study are unnecessary.

For clarity, let $K$ be diagonal on integer fluxes with $K(n)=\prod_e\mu_{n_e}\prod_v b_{(\partial n)_v}$. Let $D_s$ here denote the spatial convolution with kernel $\prod_e b_{\Delta n_e}$. The transfer $R=\sqrt K D_s\sqrt K$ has the same nonzero spectrum as the symmetric physical transfer. On the Gauss sector $P$ the divergence vanishes. Its complement $Q$ has at least two nonzero divergences. Thus $KQ=O(\delta^2)$, $D_s-I=O(\delta)$ and $C=QRP,\ QRQ$ are both $O(\delta^2)$. Near $1+O(x)$ the Schur complement on $P$ gives $PRP+C^*C+O(\delta^6)$.

Changes in flux form conserved integer currents on one or two spatial layers, with vertical edges balancing the intermediate divergences in $C^*C$. Each nonempty support has at least four edges. The sum of terms using any higher harmonic is $o(\delta^4)$ by the new tail bound and three other occupied edges. This estimate is in operator norm by summing the absolute coefficients of shifts on the fixed strip. Four unit edges give precisely a spatial square in either orientation or a vertical square on one edge in either orientation. On fixed fluxes the resulting contribution is
$$
 2\delta^4(|E|I+\sum_{p\in P_4}\cos\Theta_p)+o(x).
$$
In particular projecting away $Q$ at the start would miss a common energy shift.

Multiply each step by $\exp[-2\delta^4(|E|+|P_4|)]$. With $\Theta_p$ the signed phase around a square and $a$ the fixed spatial spacing, the dimensionless limiting Hamiltonian on the Gauss sector is
$$
 aH=\frac{g^2}{2}\sum_e n_e^2+\frac1{g^2}\sum_{p\in P_4}(1-\cos\Theta_p).
 \tag{8}
$$
For the passage to strong convergence at positive elapsed time and convergence of the low gaps, the rest of the proof in [§3, control of the limit](COLLECTIVE_SHAPE_MOTION.md) applies unchanged. In detail, the off-sector lift of any limiting eigenvector is $O(\delta^2)$, the residual is $o(x)$ by the above tail and the uniform temporal estimate on polynomially weighted flux vectors, and the step norm is at most $1+O(x)$. Telescoping and density give strong convergence. The lower bound $1-K(n)\ge c\min(x|n|^2,1)$ on nonzero conserved fluxes keeps competing low eigenvectors tight. It depends only on the unchanged temporal coefficients. This is a time limit on a fixed graph, with no spatial continuum or infinite-volume claim.

## 5 · Checks, calibration error and scope

The [calculation](scripts/winding_selector.py) uses a tensor cosine basis for all three arclength directions, including both pair potentials with the same middle coordinate. With three through six modes per direction, 96 to 160 bend angles and 24 to 32 Gauss–Legendre points, the unadjusted result is $\rho(1)\simeq0.873284$. This matters exponentially. Keeping the former clock at the unadjusted scale would multiply the **leading magnetic coefficient** by $(\rho(1)/(10/13))^{8N}$, about 11.3 million at $N=16$. It would not multiply the measured gap by that factor.

Fitting only the interval scale gives $s_*\simeq0.91776784,0.91776863,0.91776862$ with three, four and five modes. An independent six-mode evaluation at the last value returns $0.769230717$ against $10/13\simeq0.769230769$. Moving the scale down or up by 0.001 gives $0.767802,0.770656$ in a four-mode test. Existence is analytical. The decimal estimate is a finite-resolution calculation. To preserve the exact limiting coefficient on a prescribed clock one needs relative error $o(1/N)$ in $\rho$ or a matching time recalibration.

For $g=0.83$ on one square, use the **full** four-link transfer, including states with nonzero divergence. The table gives the gap in units of $1/a$ with each integer flux cut at $\pm6$. The independent target diagonalizes (8) on the conserved single integer with cutoff 24. The unit energy column tests the electric term alone.

| Scale and clock | $N$ | Unit energy | Square gap |
|---|---:|---:|---:|
| $s=1$, own clock | 4 | 0.386314 | 2.725802 |
| | 8 | 0.348885 | 1.939895 |
| | 12 | 0.344953 | 1.833258 |
| | 16 | 0.344508 | 1.821372 |
| Matched, earlier clock | 3 | 0.359318 | 2.224665 |
| | 5 | 0.346223 | 1.867373 |
| | 7 | 0.344667 | 1.825608 |
| | 8 | 0.344526 | 1.821859 |
| | 9 | 0.344477 | 1.820548 |
| Limiting target | | 0.344450 | 1.819842 |

The flux cutoff comparison uses 6,561 and 28,561 states. At matched $N=9$ their gaps differ by about $5.4\,10^{-7}$. This is a stability check, not a rigorous truncation bound. The first few rows of each sequence use direct angular evaluation of the temporal ring to check the asymptotic determinant formula. Later rows use that formula. The [data](data/winding_selector.json) include every case, including the scalar basis convergence and the separate control experiments.

### Verification boundary

* [WindingSelector](UnifiedTheory/Audit/WindingSelector.lean), [PassiveBend](UnifiedTheory/Audit/PassiveBend.lean) and [MobileTwist](UnifiedTheory/Audit/MobileTwist.lean) have 12, 11 and 6 declarations audited by [the first](scripts/CheckWindingSelector.lean), [second](scripts/CheckPassiveBend.lean) and [third](scripts/CheckMobileTwist.lean) check files. They cover algebraic steps, including the local weighting, phase cancellation and inequalities.
* [CriticalRing](UnifiedTheory/Audit/CriticalRing.lean) adds [eight checks](scripts/CheckCriticalRing.lean) on the current algebra and the calculation of the surviving shift from its input moments.
* [AxisWinding](experiments/clock_flux/AxisWinding.lean) has nine checks against the other workstream's actual theorem. The [bridge runner](experiments/clock_flux/check_axis.sh) verifies the source digest before compilation. The film checkout is a separate Lean project.
* The operator bounds, heat-loop comparison, calibration and transfer limit are written arguments. The 46 Lean checks do not certify those end-to-end claims. The two films are unchanged.

The original exchange charges for motion in the measured phase. The new one shields radial motion by selecting a direction and imposing a pin rule. The unresolved physical question is what could select that rule and stabilize separated active and isotropic sites. One direct discriminator is the first experiment in §3. Hold the axes fixed, vary one radius and measure whether the loop angle drifts. Measuring the final gap alone cannot distinguish these calibrated models.
