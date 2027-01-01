# Two conserved currents can confine a shape clock

21 December 2026 · [Experiment](scripts/conserved_flux_shapes.py) · [Data](data/conserved_flux_shapes.json) · [Lean algebra](UnifiedTheory/Audit/ConservedFluxShapes.lean) · [Previous free bridge](FREE_SHAPE_BRIDGE.md)

**What works.** One compact Abelian gauge field on a connected graph supplies two independent electric winding numbers. When prepared, they survive arbitrary square moves. A local coupling of the two returning currents to one Gaussian marker gives a smooth energy that confines both shape coordinates. Individual electric currents can fluctuate throughout the calculation.

**What the original model leaves open.** Square moves starting in the zero sector cannot prepare those windings. The ground energy favors zero. The graph, the preparation, the displacement coupling and the use of a clamped thermal marker at each internal shape are choices. Exact conservation at finite resolution also needs a change to two link phases. These results do not show that the unconstrained vacuum selects a shape, that mobile markers realize the same measure, or that a cosmological constant has been generated.

The inspiration is the use of fluxes to stabilize a shape in [De Luca, Silverstein and Torroba, §§2.2 and 4](https://arxiv.org/html/2612.30255v1#S4). In [our Bianchi II geometry](BIANCHI_II_VACUUM_CLOCK.md), stretching one base direction and shrinking the other preserves the local scalar curvature and volume. Adding only a function of those two observables cannot measure the distortion. Here the two independent contributions come from a different, explicitly specified electric system. There is no identification with the paper’s extra dimensions or wall fields.

**Follow-up on vacuum selection and mass gaps.** [The combined results](MASS_GAP_FROM_FLUX.md) separate the original gauge system, the confined shape transfer, the matter extension and the Wilson lattice. The [joint model](JOINT_FLUX_GAP.md) has a unique gapped ground state once small six-link hopping is added. The continuum Yang–Mills question remains open.

## 1. Where the two charges come from

Use the [free bridge’s fixed-graph Hamiltonian](FREE_SHAPE_BRIDGE.md#7--return-to-unifiedtheorys-physical-square). Every simple four-cycle contributes a magnetic shift. On one isolated square even the circulating integer changes under that shift.

Take two copies of the following arm and identify only their vertex O. Arrows define the signs of the integer currents.

~~~text
             s
        O ───────► A
        │          ▲
        └─► F ─► H ┘      bypass of three edges
        A ─► B ─► C ─► D ─► E ─► O
~~~

The graph has 15 vertices, 18 edges and two cycles of each length 4, 6 and 8. The eight edges of the two squares are disjoint. For each arm, Gauss balance at the seven vertices other than O forces the nine currents to have the form

$$
n(w,k)=(w-k,\ k,k,k,\ w,w,w,w,w),\qquad w,k\in\mathbb Z.
$$

The arm balances separately at O. Its observable $w$ is the last incoming edge, or equivalently the sum of the two outgoing currents on that arm. A square move changes $k$ by one and leaves $w$ invariant. Every two Gauss states with the same pair $(w_1,w_2)$ are connected by such moves. The electric energy is diagonal. Thus the joint winding projections commute with the limiting Hamiltonian. The two winding numbers label independent sectors of a single field.

### Preparing and relaxing the field

Multiplication by the Wilson loop around a directed six-cycle adds one to that arm’s shortcut and five return edges. It preserves Gauss balance, is reversible and maps $(w,k)$ to $(w+1,k)$. This is an external preparation operation. The local square dynamics cannot perform it. An exhaustive unit-edge box test found 49 Gauss states in nine sectors.

Within one arm, in units of inverse lattice spacing, the actual relaxed Hamiltonian is the two-sided tridiagonal operator

$$
H_{kk}=\frac{g^2}{2}\left[4(k-w/4)^2+\frac{23w^2}{4}\right]+\frac1{g^2},
\qquad H_{k,k\pm1}=-\frac1{2g^2}.
$$

Its lowest energy obeys
$$
\frac{23g^2w^2}{8}\ \le E_w-E_0\ \le 3g^2w^2 .
$$

For the lower bound Fourier transform $k$ to the angle. The shifted derivative has squared norm at least the squared derivative norm of the modulus, by differentiating amplitude and phase away from zeros and using $H^1$ approximation. The cosine potential is unchanged. For the upper bound insert the reflection-even zero-sector ground state, for which the mean of $k$ vanishes. These are infinite-lattice-in-$k$ estimates on a fixed spatial graph.

At $g=0.83$, loading both unit loops onto the ground state costs 4.1334. The squared overlap with the new sector ground state is 0.92144. Minimizing over both square currents leaves a cost of **3.99806**, inside the analytic interval $[3.961175,4.1334]$. The cutoff change from 10 to 18 is below $10^{-12}$ per arm. At unit winding the shortcut current has mean 0.79355 and variance 0.28411. Its sum with the bypass current has exactly zero variance. Relaxation here means minimizing energy within a sector. No dissipative evolution is assumed.

[The spectral proof](WINDING_HAMILTONIAN_GAP.md) includes the infinite current tails and gives a gap of at least $2g^2/a$ for the original gauge Hamiltonian. At $g=0.83$ the neutral square mode lies below every nonzero winding. [The vacuum calculation](WINDING_VACUUM_SELECTION.md) shows how adding neutral fermion rings changes the sector ordering.

## 2. How the currents reach the shape

Keep [the original marker](SHAPE_OSCILLATOR_EXCHANGE.md#1--the-precise-input) and [the shape coordinates](SHAPE_CLOCK_CONNECTION.md#1--where-the-complex-number-comes-from),

$$
H_S=\tfrac12(p^TS^{-1}p+y^TSy),\qquad
S=\frac1v\begin{pmatrix}1&u\\u&u^2+v^2\end{pmatrix},\quad v>0 .
$$

**Added interaction.** At O compare a bare marker with a copy of its Hamiltonian shifted on one canonical pair. Take $X=\kappa w_1 e_1$ and $P=\kappa w_2 e_1$. Let $D(X,P)$ be a Weyl displacement with $D H_S D^\dagger=H_S(y-X,p-P)$. Define

$$
H_{\rm contact}=(1-t)H_S+t\,D(X,P)H_S D(X,P)^\dagger,\qquad 0<t<1 .
$$

The return edges are incident at O. The charges commute with each other, with the Gauss generators and with the marker variables. The first arm shifts position, the second shifts conjugate momentum. This is a chosen interaction with two local electric readings. There is no magnetic background or independent second photon field.

Completing the two squares, using $(S^{-1})_{11}=S_{22}$, gives the operator identity in each sector

$$
H_{\rm contact} = D(tX,tP)H_S D(tX,tP)^\dagger+
\frac{t(1-t)\kappa^2}{2}\,
\underbrace{\frac{w_1^2+w_2^2(u^2+v^2)}{v}}_{C(w_1,w_2;u,v)} .
$$

The displacement is independent of $S$ at fixed charge. It cancels in overlaps when applied at both endpoints. The entire oscillator spectrum shifts by the same scalar. This identity also holds for the sum with the limiting gauge Hamiltonian, since the unitary commutes with it. Minimizing over $k_1,k_2$ adds a shape-independent constant. A second numerical test constructs the mixed oscillator in the original undisplaced Fock basis. The worst error over the first six levels in 15 settings decreases from $3.69\times10^{-4}$ to $1.49\times10^{-11}$ or less when the cutoff grows from 8 to 14 states per mode.

### Why two independent contributions matter

Put $x=|w_1|$, $y=|w_2|$. Then
$$
v(C-2xy)=(x-yv)^2+(yu)^2 .
$$

* For $xy>0$, the unique minimum is $u=0,\ v=x/y$. Either sign of either winding gives the same preference.
* For one occupied arm, $C$ tends to zero along $u=0$ and $v$ tending to zero or infinity. With both windings zero it vanishes everywhere.
* Sending both unit readings into a **single position vector** $(1,1)$ instead gives $[(1+u)^2+v^2]/v$. It appears stable at $v=1$ on rectangles, yet along $u=-1$ it goes to zero with $v$. The choice of two independent quadratic contributions matters.
* With $t=1$ the Hamiltonian is just a displacement, with no spectral shift. At $t=1/2$ the shift is largest.

### Thermal readout

Use a separate clamped marker trace at each interior shape of the earlier real bridge. The ratio of thermal traces at inverse temperature $\tau$ is $\exp[-\tau t(1-t)\kappa^2 C/2]$, since the unshifted spectrum is independent of shape. At equal unit windings $C=2\cosh r$, where $r$ is distance from $(0,1)$. Removing a common factor **within that sector** gives

$$
w(r)=\exp[-\lambda(\cosh r-1)],\qquad \lambda=\tau t(1-t)\kappa^2 .
$$

Thus $t=1/2$, $\tau=1$, $\kappa=0.2$ give $\lambda=0.01$. The measured two coordinate curvatures of the added energy at the center in $(u,\log v)$ are 0.01 each. Removing the minimum separately from different sectors would change their relative weights. In the unprepared problem the nonnegative shift only increases the cost of charged sectors.

This construction is a gauge register driving a conditional shape measurement. The held charges can be reused across the intermediate markers as successive local controls. Applying the resulting normalized law to every link of a target graph below assumes identical preparations. It does not derive global broadcast, unrestricted quantum motion of the shapes or a gravitational momentum constraint. The arm ground states have zero mean plaquette sine in the real flux basis. That limited check cannot establish the full spacetime momentum law.

## 3. What survives at finite time resolution

In the symmetric transfer $R=\sqrt{K}D_s\sqrt{K}$ of [the previous calculation](FREE_SHAPE_BRIDGE.md), the convolution entry is a product of $b_{|\Delta n_e|}$. At finite length $M$, even a six-cycle has a nonzero coefficient. From the zero configuration the direct unit six-cycle entry is $\delta^6\mu_1^3$ and the square entry is $\delta^4\mu_1^2$, with $\delta=b_1(M)$. Changing a winding between Gauss states requires changing all five return edges and at least one outward edge.

| Free driver hops | Direct winding entry divided by square entry |
|---:|---:|
| 8 | 0.271097 |
| 16 | 0.017970 |
| 24 | 0.000759 |
| 32 | 0.0000267 |

These ratios concern specific matrix entries. They are neither probabilities nor bounds on the full dynamics. Exact unassisted sector conservation follows for the limiting generator. Eight hops is a poor regime for assuming it in the original finite transfer.

### An optional local change

At each spatial slice add an independent uniform angle to the phase of each of the two incoming return links at O. Use each angle consistently in both neighboring temporal faces. This can be implemented by an extra rotation of the hopping phase while keeping the scalar overlap and ring parameters fixed. Integrating an angle gives $\int e^{im\theta}d\theta/(2\pi)=1_{m=0}$. Therefore the transfer entry is multiplied by

$$
1_{n'_{E_1O}=n_{E_1O}}\;1_{n'_{E_2O}=n_{E_2O}}.
$$

This holds even at intermediate steps that violate Gauss balance. Read the incoming edges themselves in this version. Off the Gauss sector the outgoing sum can differ. The multiplication preserves positivity by block compression. Every physical square shift is unchanged. In the expansion into vertical squares the two filtered links lose a state-independent contribution, which affects the common energy offset. One shared angle conserves only the sum. It still lets $(1,1)$ mix with $(2,0)$.

On an 86-state submatrix including all 49 unit-box Gauss states, an extra Gauss state and 36 single-edge defects, nine roots of unity integrate every phase polynomial in the box exactly up to rounding. At eight hops the shared-angle entry from $(1,1)$ to $(2,0)$ with zero bypass currents was $2.43\times10^{-4}$. With separate angles the maximum off-block entry was $2.43\times10^{-17}$. The selection identity applies to the full integer lattice. The numerical submatrix serves as a sign and indexing check.

**Using the original clocks as controls.** Each uniform angle can instead be approximated by the sum of $J$ independently read free eight-hop angles. This adds a control operation at the return links. It needs no new distribution of shapes. By [the free harmonic bounds](FREE_SHAPE_BRIDGE.md), every unequal pair of return labels receives a multiplier at most $b_1(8)^J$. Equal labels keep unit multiplier. The original matrix has nonnegative entries, so domination applied to absolute values of test vectors gives

$$
\|R_J-R_{\rm uniform}\|\le (0.534455)^J\|R\| .
$$

Here 0.534455 rounds the first moment upward. With 24 copies per return the one-step relative bound is below $2.96\times10^{-7}$. The sampled submatrix gives $7.84\times10^{-8}$. This is approximate protection with an explicit resource cost. Over $N$ raw steps telescoping gives the bound $N b_1(8)^J\|R\|^N$. Such a bound alone does not control renormalized long-time errors.

## 4. Confinement and the clock test

Weight every interior shape of the bridge by $w$. Both endpoints are the minimum. The scalar radial kernel is $h^3=\operatorname{sech}^3(r_{ij}/2)$ with invariant area $d\mu=\sinh r\,dr\,d\theta/(4\pi)$. For any positive strength the one-site integral is $1/(2\lambda)$. Define $f_1(z)=h(o,z)^3$ and $f_{k+1}(z)=\int h(z,z')^3 w(z') f_k(z')d\mu(z')$. The midpoint law for $2k$ hops is proportional to $w f_k^2d\mu$.

Every $f_k$ decreases radially. Reflect two targets into each other across their perpendicular bisector. Pair each integration point on the side containing the center with its reflection. On that side both the difference of the radial source weights and the difference of the kernels for the nearer and farther targets are nonnegative. This proves the induction. Multiplication by $f_k^2$ can only reduce the outer tail relative to the normalized single-site distribution. Consequently, before any angle conditioning,

$$
\Pr(r>R)\le e^{-\lambda(\cosh R-1)},\qquad
\mathbb E[r^2]\le 2/\lambda .
$$

This is uniform in even length. The bound weakens as $\lambda$ goes to zero. The detector that sees only the total loop angle cannot impose such a bound on the original free bridge.

| Strength | Midpoint RMS at 8 | At 32 | At 512 | Best hops tested | Peak $b_1-b_2$ | Weight retained at 8 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3.572 | 7.828 | 34.312 | 8 | 0.41729 | 100% |
| 0.0001 | 3.482 | 4.773 | 4.790 | 8 | 0.41923 | 97.4% |
| 0.001 | 3.204 | 3.703 | 3.704 | 8 | 0.42655 | 84.7% |
| 0.01 | 2.590 | 2.685 | 2.685 | 8 | 0.43875 | 45.1% |
| 0.1 | 1.761 | 1.765 | 1.765 | 14 | 0.45072 | 5.13% |
| 1 | 0.982 | 0.982 | 0.982 | 54 | 0.46600 | 0.0127% |

$b_m$ is the expected cosine of $m$ times the loop angle. The weighted scan covers even lengths 4–512 and harmonics 1–12. Order two was the strongest competitor within numerical tolerance. The last column is the expected acceptance if free loops are reweighted by the product of the normalized site weights. At 512 hops and strength 0.01 it falls to roughly $5.5\times10^{-82}$. The calculation uses direct transfer integration. A benefit per accepted loop need not translate into faster sampling. The eight-hop score and the long-time Hamiltonian test answer different questions.

At strength $0.01$, [the all-mode comparison](SHAPE_TRANSFER_GAP.md) now proves the eight-hop maximum over all even lengths and harmonics and gives an absolute spectral gap for the normalized transfer. Including the accumulated clock angle, the log gap is at least $0.09339531$ per hop.

For sufficiently small positive strengths there is an analytic persistence result. At each fixed length all scores converge uniformly in the harmonic index to their free values by dominated convergence of the product weight and boundedness of every cosine. Thus the strict eight-hop advantage over four and six persists. Write $P_m^\lambda(M)$ for unnormalized harmonic returns. The inequality $P_0^\lambda(10)>P_0^\lambda(8)$ also persists. Even returns are log convex by Cauchy–Schwarz for the symmetric transfer, so the denominator increases thereafter. The order-one radial kernel is nonnegative. Hence for $M\ge10$ even, $P_1^\lambda(M)\le P_1^0(M)\le P_1^0(10)$. Since even harmonic returns are nonnegative, the separation from the strongest competitor is at most $P_1^0(10)/P_0^\lambda(10)$, tending to 0.39035 below the free eight-hop margin 0.41729. This argument does not locate the end of that interval.

## 5. Recovering the gauge Hamiltonian on the weighted clock

Use the normalized conditional law for each link of a fixed finite simple bipartite target graph. Here $M$ refers to its bridge length. Write $T_m$ for the free kernel $h^3 U^m$ and $T_m^\lambda=\sqrt w\,T_m\sqrt w$. A common normalization of the site weight cancels from the harmonic ratios. We prove the leading transfer estimates for $0<\lambda\le 0.01$, conditional on the free return formulas and the fixed-graph limit argument in [the free bridge](FREE_SHAPE_BRIDGE.md) and [collective shape motion](COLLECTIVE_SHAPE_MOTION.md).

### An all-harmonic estimate

For $m\ge2$, the free return bound gives $\|T_m\|\le2/(m+1)$. Indeed each column of $T_m^k$ has squared norm $P_m^0(2k)$ by homogeneity and reversal. Thus $\|T_m^k f\|_2\le\|f\|_1\sqrt{P_m^0(2k)}$ for compactly supported tests. The spectral theorem and density exclude spectral support above that modulus. The same argument gives $4/\pi$ and 1 for orders zero and one. Multiplication by $\sqrt w$ is a contraction, so all bounds persist. The endpoint vector has squared norm at most $1/2$. Hence
$$
\sum_{m\ge2}P_m^\lambda(M)\le\tfrac12\sum_{m\ge2}(2/(m+1))^{M-2}=O((2/3)^{M-2})
$$
for even $M\ge4$.

To beat that bound it suffices to keep $P_1^\lambda(4)>2/9$. In the radial coordinates $x,y,z=\sinh^2(r_i/2)$ at the three interior sites, the order-one angular average gives the nonnegative integrand
$$
F=\frac{1+y}{(1+x)(1+z)(1+x+y)^2(1+z+y)^2}.
$$
The tilt is $e^{-2\lambda(x+y+z)}$. Write $p=\int F=5/6-\pi^2/18$. Integrating $x$ first gives $\int (1+x)F=1$ and likewise for $z$. For the middle moment set
$$
I(y)=\int_0^\infty\frac{dx}{(1+x)(1+x+y)^2}
=\frac{\log(1+y)-y/(1+y)}{y^2}.
$$
Substitution $t=y/(1+y)$ gives
$$
\int (1+y)F=\int_0^\infty(1+y)^2 I(y)^2dy
=\int_0^1\left(\sum_{j\ge0}\frac{t^j}{j+2}\right)^2dt
=\frac13+\frac{\pi^2}{9}.
$$
For the last equality group pairs by their total degree $n$. Their integrated sum is $2(H_{n+2}-1)/[(n+1)(n+4)]$ with $H_j$ the harmonic number. Splitting the denominator and telescoping gives $\frac23\sum_{k\ge2}k^{-1}[(k-1)^{-1}+k^{-1}+(k+1)^{-1}]$. Therefore
$$
P_1^\lambda(4)\ge p-2\lambda(2+1/3+\pi^2/9-3p)
\ge 0.23352417 > 2/9 .
$$

Log convexity gives successive even-return ratios at least $P_1^\lambda(4)/P_1^\lambda(2)>4/9$, since $P_1^\lambda(2)\le1/2$. This proves $b_1>b_m$ for all $m\ge2$ and even $M\ge4$ in the stated strength range, and $\sum_{m\ge2} b_m=o(b_1)$. The proof establishes the winning harmonic, leaving the optimal length at a specified positive strength to the scan.

### The time calibration

The radial order-zero and order-one operators are compact for positive strength, by the integrable site weight and $h\le1$. Both radial kernels are strictly positive. The order-zero kernel strictly exceeds the order-one kernel at positive radii by the strict triangle inequality in the angular integral. Applying the zero-order Rayleigh quotient to the positive first-order eigenvector proves a strict gap between the two top eigenvalues. Positivity, simplicity and the absence of an opposite extremal eigenvalue follow by taking absolute values and using strict kernel positivity. The endpoint vectors have positive overlaps with the leading eigenvectors. Hence $\delta=b_1\sim C\rho^M$ for $0<\rho<1$. The preceding bounds give $\rho>(2/3)/(4/\pi)>e^{-1}$.

Use the **new** $\delta$ in $x=\tau_{\rm step}/a=2g^2\delta^4$, $L=4M$, $\alpha=-\log(1-g\sqrt x)$. Then $Le^{-L}=o(x)$ and the temporal generator is unchanged. The absolute tail just proved suffices at leading order. In the Gauss complement two vertices have nonzero divergence. Thus $KQ=O(\delta^2)$, $D_s-I=O(\delta)$ and the off-block transfer is $O(\delta^2)$. In the one-layer term and the leading two-layer Schur correction, a nonempty conserved support contains at least four edges. A higher harmonic costs $o(\delta)$ on one of them. Only unit squares survive at order $\delta^4$. The vertical squares add a common shift. As in [the fixed-graph reduction](WINDING_SELECTOR.md#the-fixed-graph-limit), the leading generator on Gauss states after that shift is
$$
 aH=\tfrac12g^2\sum_e n_e^2+\frac1{g^2}\sum_{p\in P_4}(1-\cos\Theta_p).
$$
This argument does not claim the earlier sixth-order correction, a spatial continuum or the same dynamics if the time step is left unchanged.

### An independent spectral check

For strength 0.01 and $g=0.83$, the four links of a single target square fluctuate independently in the finite transfer, including states with nonzero divergence. The limiting gap is 1.819842007. The electric unit is $g^2/2=0.34445$.

| Hops | Electric unit | Four-link gap | Change from cutoff 4 to 6 |
|---:|---:|---:|---:|
| 24 | 0.35126084 | 2.00519074 | $1.43\times10^{-6}$ |
| 36 | 0.34516454 | 1.83891186 | $4.18\times10^{-7}$ |
| 48 | 0.34452585 | 1.82186011 | $3.62\times10^{-7}$ |
| 60 | 0.34445806 | 1.82005643 | $3.56\times10^{-7}$ |
| 72 | 0.34445086 | 1.81986480 | $3.55\times10^{-7}$ |

At 72 hops $x$ is only $8.98\times10^{-12}$. The original direct solver loses about $9.45\times10^{-5}$ in the gap. To avoid subtracting two eigenvalues close to one, the script computes the temporal diagonal differences at 55 decimal digits. It works with $P$ the Gauss projector, $Q=1-P$, $A=(PRP-I_P)/x$ and $C=QRP/\sqrt{x}$. A transfer eigenvalue $1+tx$ satisfies
$$
 t\in\operatorname{spec}\big[A+C^\ast((1+tx)I_Q-QRQ)^{-1}C\big].
$$
The solver includes the full complement through a resolvent series. It bounds $\|QRQ\|$ by the largest off-sector diagonal of $K$ times the fourth power of the largest one-link convolution row sum. For $|t|\le20$ every retained run makes the geometric remainder in the effective matrix smaller than $2\times10^{-13}$ in exact arithmetic. The raw finite transfer and this calculation agree within $3\times10^{-12}$ at 24 hops. Both use the normalized determinant approximation. Cutoff comparisons and solver drift are diagnostics, without interval certification.

## 6. Scope and reproduction

The [31 Lean declarations](UnifiedTheory/Audit/ConservedFluxShapes.lean) cover the arm parametrization, winding invariance and preparation, return selection after angular integration, support and electric identities, the displaced quadratic, shape minimization, a log-convex induction and entry attenuation. The [axiom audit](scripts/CheckConservedFluxShapes.lean) checks each declaration. The oscillator interpretation, Fourier and integral estimates, midpoint argument and spectral limits above are written mathematics. The numerical checks use Python with NumPy, SciPy and the SymPy dependency of the existing marker code.

~~~sh
lake build UnifiedTheory.Audit.ConservedFluxShapes
lake env lean scripts/CheckConservedFluxShapes.lean
python3 -B scripts/conserved_flux_shapes.py
~~~

The numerical run is read-only. Add the option `--write` to regenerate the JSON. The data file includes the thermal parameters through the strength and displacement at unit inverse temperature and equal mixture.

**Remaining physical question.** The gauge model explains how two independent readings can persist after preparation. It also excludes spontaneous loading by the limiting square moves. A theory of vacuum selection would need a mechanism that changes the relative cost or the initial sector. Neither suppressing leakage nor increasing the precision of the clock selects a nonzero pair.

