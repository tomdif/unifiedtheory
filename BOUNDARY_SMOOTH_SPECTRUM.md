# Boundary measurements on two smooth fillings

18 December 2026 · Companion to [the chronological-order comparison](BOUNDARY_SMOOTH_DISCRIMINATION.md)

**Setting.** Cut two coordinate balls out of a closed homotopy four-sphere $X$. Equip the remaining compact cylinder $C_X$ with a smooth **Riemannian** metric equal to $ds^2+\gamma$ on both prescribed end collars, with $\gamma$ the unit round $S^3$ metric. Write $V$ for its volume. The parameter in a heat response is an auxiliary probe parameter. No continuation from a singular Lorentz metric, physical evolution equation, or equality of Euclidean and causal path weights is assumed.

We get three levels of discrimination. A single boundary mode excludes a specified family when it decays. Its growth can be imitated on the ordinary cylinder. The full spatial response separates the smooth fillings. An optimization of the single-mode rate over all collar-compatible metrics has an exact answer in the negative Yamabe case.

## 1 · A ground state that must be visible

Let $a=8\sqrt2\,\pi$. Take as input [OpenAI, *The exact Yamabe invariant of an exotic four-sphere*, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf). Denote the example there by $E$. It has $Y(E)=-a$. The argument below works for every $X$ with $Y(X)\le-a$. It uses a separate geometric assertion from the [verified existence statement](https://math.mit.edu/~drew/exotic4sphere/).

Use the real scalar operator $L_g=6\Delta_g+R_g$ with **nonnegative** Laplacian and Neumann boundary conditions. Its form on $H^1(C_X)$ is
$$
 Q_C(u)=\int_{C_X}(6|\nabla u|^2+R_gu^2)\,dV_g.
$$
Let $\lambda_1^N(g)$ be its least eigenvalue. For every collar-compatible filling of this type,
$$
 \boxed{\quad\lambda_1^N(g)\sqrt V < -a.\quad}
$$

**Proof.** Close each end with a nonnegative-scalar-curvature four-ball that is an exact product near its boundary. For example start with a concave radius function that is the radial coordinate near the center and constant near the other end, with derivative between zero and one. Scale it to have final radius one. The scalar curvature $6[(1-f'^2)/f^2-f''/f]$ is nonnegative. See [warped and torpedo metrics, §2](https://ivv5hpp.uni-muenster.de/u/jeber_02/papers/gromovlawson.pdf#page=6). The resulting smooth closed manifold is $X$.

On this closed metric take a positive Yamabe minimizer $u$, available by the [Yamabe theorem](https://math.jhu.edu/~js/Math646/schoen.yamabe.pdf). Its closed energy is at most $-a(\int_X u^4)^{1/2}$. Both caps contribute strictly positive energy since their cylindrical parts have scalar curvature 6. Put $m=\int_{C_X}u^2>0$. Restriction to the cylinder is an admissible Neumann **form** test, regardless of its normal derivative. Thus
$$
 \lambda_1^N m\le Q_C(u)< -a\left(\int_X u^4\right)^{1/2}
 \le -a\,m/\sqrt V .
$$
The last step uses Hölder. This gives strict inequality even if the closed invariant is attained. The [Lean lemma](UnifiedTheory/Audit/BoundarySmoothDiscrimination.lean) `boundary_gap` proves this last comparison given the energy, cap and norm hypotheses.

**Readout from either end.** On either boundary component let $b$ be its constant positive function with unit boundary $L^2$ norm. For an orthonormal Neumann eigenbasis of $L_g$ define the heat signal
$$
 H_b(t)=\sum_j e^{-\lambda_j t}
       \left|\int_{\partial_{\rm chosen} C_X} b\,\phi_j\,dS\right|^2,\qquad t>0.
$$
It is the boundary pairing of the restricted heat kernel. Smooth elliptic spectral theory gives convergence at positive time. The ground state on a connected manifold is simple and strictly positive up to this Neumann boundary, by the strong maximum principle and reflection on the product collar. See related [principal-eigenfunction positivity results](https://d-nb.info/1328282546/34#page=2) and [boundary heat expansions](https://arxiv.org/abs/2505.15092). Its coefficient $w_1$ is positive. Multiplying by $e^{\lambda_1 t}$ leaves a convergent sum tending to $w_1$, by domination at any fixed positive starting time. Therefore
$$
 -\lim_{t\to\infty}\frac{\log H_b(t)}t=\lambda_1^N.
$$
On the ordinary round product of any length the ground state is constant and $\lambda_1^N=6$. Its response decays. On the specified exotic fillings the response grows. Sign needs no volume measurement. Quantitative comparison with $a$ needs $V$. Neither a lower bound on $w_1$ nor a universal time to resolve the leading term follows from the eigenvalue inequality alone.

### One family can have both obstructions

The spheres in the monopole and Khovanov papers need not be the same. Take $Z$ as in the [nonembedding argument](BOUNDARY_SMOOTH_DISCRIMINATION.md) and consider $X_m=E\#(\#^m Z)$. By [*Polynomial monopole degrees*, Theorem 4.1 and Corollary 4.2](https://github.com/openai/math/blob/main/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf), a monopole degree $\nu(X_m)$ is polynomial in $m$ with $\nu(E)\ne0$. Hence except at finitely many positive integers it is nonzero and $Y(X_m)\le-a$. Every positive $m$ has the $Z$ summand, so [Theorem 1.1(2–3) of the Khovanov paper](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf) applies. This gives common examples for the causal and Riemannian results without choosing an unverified first value of $m$. No exact Yamabe value for $X_m$ is used.

## 2 · The sharp optimized boundary number

Define
$$
 \mathcal B(C_X)=\sup_{g\ {\rm with\ fixed\ round\ collars}}
             \min\{0,\lambda_1^N(g)\sqrt{V_g}\}.
$$
For $Y(X)<0$ the proposed identity is $\mathcal B(C_X)=Y(X)$. For the ordinary cylinder $\mathcal B=0$ by the round product. In particular $\mathcal B(C_E)=-8\sqrt2\,\pi$ as an unattained supremum. This optimization varies the interior metric and total volume. It is not a single experiment on an unknown filling. For background on nearby boundary invariants see [Akutagawa and Botvinnik](https://arxiv.org/abs/math/0008138).

The upper bound is §1 with $a=-Y(X)$. For the reverse inequality fix a unit-volume Yamabe metric on $X$ with constant scalar curvature $s<0$. We describe the estimates to keep control of the **pointwise** lower scalar bound during puncture. A bound on integrated negative curvature alone would not control the lowest eigenvalue from below.

1. In normal coordinates write $g=g_{\rm flat}+h$ with $h=O(r^2)$, $\partial h=O(r)$ and $\partial^2 h=O(1)$. In two disjoint balls replace $h$ by $\chi h$, using a smooth cutoff in $\log r$ equal to zero for $r\le\epsilon^2$ and one for $r\ge\epsilon$. It can be chosen with $r|\chi'|+r^2|\chi''|\le C/|\log\epsilon|$. Scalar curvature in coordinates is linear in the second derivatives with coefficients smooth in $g,g^{-1}$, plus quadratic terms in first derivatives. The resulting scalar is $\chi s+O(\epsilon^2+1/|\log\epsilon|)$ uniformly in the annuli. It is at least $s-o(1)$. Volume changes by $o(1)$.
2. In the flat regions take $2\rho<\epsilon^2$ and $\delta=\rho^3$. For a round warped neck write $y=f^2$ so $R=(6-3y'')/y$. With an even nonnegative smooth unit-mass mollifier supported in $[-\delta,\delta]$, set $y=\delta^2+(s_+^2*\varphi_\delta)$ in the neck coordinate $s$ (independent of the scalar constant). This is $\delta^2$ for $s\le-\delta$, has $y''\le2$, and is $s^2+C\delta^2$ for $s\ge\delta$ with $1\le C\le2$. Cut the excess $C\delta^2$ smoothly to zero over $[\rho,2\rho]$. There $y\ge\rho^2$ and $y''\le2+O(\delta^2/\rho^2)$. Thus $R\ge-O(\delta^2/\rho^4)=-O(\rho^2)$. The outer end is exactly Euclidean. The [formal arithmetic](UnifiedTheory/Audit/BoundarySmoothDiscrimination.lean) is `neck_lower`.
3. Stop each constant-radius end after enough length to supply the specified collar width times $\delta$. The neck volumes are $O(\rho^4)$, so volume tends to one. Before scaling, the nonnegative gradient term ensures $\lambda_1^N\ge s-o(1)$. Scale all lengths by $1/\delta$ to get unit-radius product collars. The product $\lambda_1^N\sqrt V$ is unchanged. Radial identification of punctures gives the same smooth filling with its chosen collar coordinates.

Taking Yamabe classes with $s\to Y(X)$ proves the lower bound. The construction allows large volume after scaling. It does not claim sharpness for prescribed total volume.

## 3 · An ordinary filling that copies every negative slope

Use the standard smooth cylinder $[0,29]\times S^3$ with metric
$$
 ds^2+\sigma_1^2+\sigma_2^2+b(s)^2\sigma_3^2.
$$
Here $\sigma_i$ are a unit round left-invariant coframe on $S^3$, with the third direction along Hopf fibers. The slice scalar curvature is $8-2b^2$ and the slice volume $2\pi^2 b$ in the [Berger normalization](https://s3.cern.ch/inspire-prod-files-1/1878bbb88c37f0a078f1646ee3b5077b#page=107). The slice has one nonzero principal curvature $b'/b$. Thus the [foliation curvature formula](https://cims.nyu.edu/~gromov/lectures%20on%20Curvature%202025/Scalar%20formulas%20NY%20lectures%20Nov2025.pdf#page=2) gives
$$
 R=8-2b^2-2b''/b.
$$

Take a smooth step $H$ from 0 to 1 on the unit interval, constant outside and satisfying $H(x)+H(1-x)=1$. For $B\ge1$ put $u=1$ up to $B=4$ and $u=3/(B-1)$ thereafter. Set $d=\min\{(B-1)/4,3/4\}$ and
$$
 b(s)=1+(B-1)\big[H((s-1)/u)-H((s-1-5u)/u)\big]
      -d\big[H(s-7)-H(s-27)\big].
$$
The first excursion has integral $5u(B-1)$ above one, the second $20d$ below one. These cancel. Both outer unit collars are round, $b\ge1/4$, the end separation is 29 and $V=58\pi^2$ for every $B$. The first excursion contains a plateau of length $4u$ at height $B$.

On the plateau use a first Dirichlet sine, constant on each sphere and extended by zero outside. Its Rayleigh quotient gives
$$
 \lambda_1^N\le8-2B^2+\frac{6\pi^2}{16u^2}.
$$
For $B\ge4$ the positive last term is $\pi^2(B-1)^2/24$. Thus the upper bound tends to $-\infty$. At $B=1$ the eigenvalue is 6. The smooth uniformly elliptic forms and their mass norms vary continuously on every compact parameter interval, so the first eigenvalue varies continuously by the variational principle. It follows that **every negative ground-state rate** can occur in this ordinary family with fixed boundary geometry and volume. Matching the rate does not match the full response or its coefficient.

### Independent discretizations

The positive ground state is unique up to scale. The left action of $SU(2)$ preserves the metric and acts transitively on each slice. Hence the positive normalized ground state is constant on each slice and the radial problem is exact.
$$
 Lf=-6(bf')'/b+Rf,\qquad f'(0)=f'(29)=0.
$$
The first scheme uses a cell-centered conservative difference with face weights $b$ and diagonal mass $b$. The second uses $\psi=\sqrt b\,f$ to obtain the ordinary one-dimensional Laplacian with potential $R+3b''/b-\tfrac32(b'/b)^2$. The two schemes treat the gradient differently. Both used the same analytic scalar formula. They are numerical convergence checks, not interval enclosures.

| Plateau $B$ | Weighted scheme | Conjugated scheme |
|---:|---:|---:|
| 1 | 6.000000 | 6.000000 |
| 2 | 1.004808 | 1.004809 |
| 3 | -8.642277 | -8.642275 |
| 4 | -22.402856 | -22.402854 |
| 6 | -60.006138 | -60.006105 |
| 10 | -181.205863 | -181.205041 |

Final grid of 720 cells per unit with four coarser levels. For a targeted false positive choose $-10/\sqrt{29}\approx-1.85695338$, beyond the guaranteed exotic ceiling $-8/\sqrt{29}\approx-1.48556271$. This target is a threshold stress test, not a computed eigenvalue on $C_E$. The 512-cell-per-unit fit gave $B=2.3459062492$. At double the resolution the two schemes gave $-1.85695308$ and $-1.85695211$. At the fitted resolution the estimated squared boundary coefficients on the two ends were $0.00600$ and $3.47\times10^{-25}$. The small value illustrates the danger of inferring a rate from a short trace. [Solver](scripts/boundary_smooth_spectrum.py) · [All grids](data/boundary_smooth_spectrum.json)

## 4 · What full boundary data can decide

There is a complementary metric-independent separation result, meaning it applies to **any fixed pair** of smooth Riemannian metrics on the two distinct smooth fillings. Use the ordinary nonnegative Neumann Laplacian, with no scalar curvature potential. Fix an orthonormal spatial basis on the two marked round boundary components. Retain the matrix elements of the heat kernel restricted to both boundary arguments, at positive integer multiples of a known time step $t_0$. Powers of a measured boundary matrix are not substituted for these separate measurements.

To see why this suffices, write $A_\lambda$ for the boundary trace Gram kernel of one eigenspace, the sum of outer products of boundary traces over its orthonormal basis. For a smooth boundary input $v$ the measured values are
$$
 H_v(nt_0)=\sum_\lambda e^{-n\lambda t_0}\langle v,A_\lambda v\rangle,\qquad n=1,2,\dots .
$$
They are all the moments, beginning at moment zero, of the finite positive measure on $[0,1]$ putting mass $e^{-\lambda t_0}\langle v,A_\lambda v\rangle$ at $e^{-\lambda t_0}$. Polynomials are dense in continuous functions on this interval, so all moments determine the measure. Polarization recovers the Gram kernels. No eigenspace is missed. A Neumann eigenfunction with zero boundary trace also has zero normal derivative, hence vanishes by boundary unique continuation. On a product collar one can first separate variables and solve the resulting ODEs from zero Cauchy data. The trace is injective on each eigenspace. Consequently the Gram rank gives its multiplicity and the traces are determined up to orthogonal basis change.

These are the data in the [Gel'fand inverse boundary theorem](https://arxiv.org/pdf/2012.04435#page=1), with [a reconstruction account by Kurylev and Lassas](https://cubo.ufro.cl/index.php/cubo/article/download/1611/1463/5353). They determine the smooth Riemannian manifold up to isometry with the marked boundary. Thus if the two fillings are not diffeomorphic, at least one finite matrix entry at some finite integer time must differ. For a given pair the sign and size of that difference are metric-dependent. No universal finite list, stability constant or practical resolution follows from this reasoning.

**One probe for two known candidates.** There is also a randomization consequence for exact data. Pick a smooth random boundary profile with independent centered Gaussian coefficients in the round harmonic basis and strictly positive variances decaying exponentially in harmonic degree. For a fixed nonzero symmetric difference matrix at a distinguishing time, some one- or two-coordinate quadratic coefficient is nonzero. Condition on all remaining coefficients. A nonzero polynomial in those Gaussian coordinates vanishes with probability zero. Thus almost surely this profile distinguishes the two responses at that time. For the same profile the time trace difference is real analytic at positive time, so a continuously randomized positive observation time also works almost surely. This is a pairwise exact-data statement. It gives no finite-precision robustness, classifier for an unknown third candidate or universal mask that works for every metric.

## 5 · Physical scope

The boundary estimates concern an auxiliary Riemannian probe on a four-dimensional filling. The causal theorem concerns a time-oriented four-dimensional history and its sampled chronological order. They are separate tests. A physical identification would require a prescription for the probe, the metric, the density and their amplitudes in the microscopic dynamics. No particle mass, instability of the physical vacuum, or transition probability between smooth sectors has been deduced here.
