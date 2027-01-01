# What the whole one-button film implies for UnifiedTheory

18 December 2026 · Research note · [Executable experiments](scripts/clock_film_unifiedtheory.py) · [Recorded data](data/clock_film_unifiedtheory.json) · [Lean bridge to OrbitCore](extensions/OrbitClock/PhaseTransport.lean)

**Main finding.** The [existing gauge-coupled Weyl walk](GAUGE_WALK_COUPLING.md) contains a two-step interference experiment that realizes the film's circle. Two spin preparations at a single source and one destination recover an oriented loop phase. This permits a controlled doubling test. The film's many-input theorem then turns phase readouts with the stated symmetries into integer flows on links. The same test sharply limits proposed dynamics made from phases alone.

**The four-sphere implication.** In the project’s capped history, wrapping time onto a circle preserves the saddle obstruction. A smooth, everywhere nonzero local clock rate with the stated boundary directions must instead accumulate path-dependent time. Section 9 gives a bound on that circulation and an ordinary-cylinder control showing why the reverse inference fails.

**Physical boundary.** We choose externally supplied links and repeatable preparations. The continuous symmetry, independent controls, unit of phase and reference orientation are assumptions of their respective experiments. The phase extracted from a closed loop is invariant under local changes of gauge. A gauge-dependent open path phase requires a reference at its ends. Neither quantity is automatically a clock measuring elapsed proper time.

## 1 · The film, chapter by chapter

The source is *The Clock With One Button*, 10 min 34 s, and the OrbitCore project. The reproduction package includes the film transcript and the original circle proofs. The symbols $S^1$, $S^3$ and $S^4$ below are three distinct spaces.

| Chapter | Test inside the project | Consequence |
|---|---|---|
| 0:00 · erase the numbers | Can a probe supply its own dial? | Two probabilities of the walk yield a unit complex signal on an Abelian loop. |
| 0:21 · double and work backwards | Double the controlled link phase and count predecessors. | Half, quarter and finer marks calibrate relative phase. A finite grid leaves aliases. A reversible mechanism must account for the missing branch. |
| 1:45 · exchange the order | Compare ordered loop products and repeated traversals. | Commuting with doubling selects continuous integer power maps on the circle. A color-resolved experiment measures a commutator. |
| 2:31 · count windings | Drive one link at a time around its entire phase circle. | The integer label measures coupling to that link. Gauge tests constrain the labels at each vertex. |
| 4:12 · build arithmetic | Add phases, concatenate operations and combine paths. | Charges add under products of characters and multiply under composition. A symmetric average of two alternatives cannot give a global charge-one phase under the film test. |
| 5:33 · infinitely many inputs and imperfect tests | Apply the many-clock theorem to link phases and a continuous-time family. | The predictor has finite support. A continuously evolving phase starting at a coordinate cannot pass uniformly to high accuracy while moving far from that coordinate. |
| 6:57 · change the ruler | Compare a deformed Weyl frame to an ordinary noisy spin readout. | All normalized spatial directions can agree. Raw polarization, band energies and a time-slice measurement separate the two. |
| 8:05 · reconstruct the circle from detours | Test an angular phase metric, a straight chord and the full sphere of directions. | Only the angular circle passes both stop tests here. The same observations can support different distances. |
| 9:43 · the assumptions matter | Separate theorems, apparatus and conjectures. | The calculations constrain a compact phase channel. They leave the origin of the gauge group, gravity and physical time open. |

## 2 · An actual clock in two steps of the Weyl walk

Use [the supplied ordered walk](GAUGE_WALK_COUPLING.md) on the infinite lattice or a cubic torus with side three or at least five. Each step applies controlled shifts in the order $x,y,z$ followed by the temporal link. With $P_j^\pm=(I\pm\sigma_j)/2$, a positive hop uses $P_j^+$ and a negative hop uses $P_j^-$. For context see [quantum walks in external gauge fields](https://arxiv.org/abs/1808.10850) and [discrete non-Abelian gauge theory](https://arxiv.org/abs/1605.01605).

Start at the origin, end at $(0,2,2)$ after two steps and measure the probability of that site, summing over the output spin and color. There are exactly two routes. Both take positive $y,z$ steps. The $x$ signs are $+,-$ or $-,+$. Displacements $-2,0,+2$ remain distinct on those tori. **Side four fails.** The two signs of a two-site displacement coincide on the periodic lattice. Eight routes now arrive. Even at zero field both probabilities are $1/4$, outside the two-route range. The audit enumerates all 64 histories for each side from two through nine. The corresponding spin matrices are

$$
 M_+ =P_z^+P_y^+P_x^- P_z^+P_y^+P_x^+
 =\tfrac18\begin{pmatrix}1&1\\0&0\end{pmatrix},
 \qquad
 M_- =P_z^+P_y^+P_x^+ P_z^+P_y^+P_x^-
 =\tfrac18\begin{pmatrix}1&-1\\0&0\end{pmatrix}.
$$

Let $A,B$ be the respective ordered link products, including temporal links. With unit input color $c$ and initial spin $(a,b)$ the only surviving output spin component is

$$
 \tfrac18[(a+b)A+(a-b)B]c .
$$

Write $W=B^\dagger A$ and $z=c^\dagger Wc$. A gauge transformation conjugates $W$ at the source and rotates $c$ by that same source transformation. With a consistently transformed preparation, $z$ is invariant. For a single scalar phase the color label is unnecessary.

Take initial spin $+Z=(1,0)$ or $-Y=(1,-i)/\sqrt2$. Their destination probabilities obey

$$
 \boxed{z=(32p_{+Z}-1)+i(32p_{-Y}-1).} \tag{1}
$$

Each probability has range $[0,1/16]$. Every number in (1) is an ensemble probability. One detection does not supply a phase. The minus sign on the second spin preparation fixes the orientation.

### The difference between one and two readings

For $z=e^{2\pi i t}$ with $t$ in turns, the first reading alone identifies $t$ with $-t$. Under doubling, $h=32p_{+Z}-1$ follows $h\mapsto2h^2-1$. This folded interval has **two** fixed points, $1$ and $-1/2$. It already violates the film's unique-zero experiment. Every later cosine under doubling still loses that sign. The second preparation recovers the missing sine.

| Phase in turns | $p_{+Z}$ | $p_{-Y}$ | $p_{+Z}$ after doubling |
|---:|---:|---:|---:|
| 0 | 1/16 | 1/32 | 1/16 |
| 1/4 | 1/32 | 1/16 | 0 |
| 1/2 | 0 | 1/32 | 1/16 |
| 3/4 | 1/32 | 0 | 0 |

For externally controlled scalar phase links, raising every link to power two squares the signal. Varying one link seen only on the first path already sweeps the entire unit circle. This is a control on repeated experiments. Advancing the walk for twice as long changes its paths and interference.

The [program](scripts/clock_film_unifiedtheory.py) imports the project's [original walk](scripts/gauge_walk_audit.py), multiplies two full $108\times108$ matrices exactly on a $3^3$ torus and confirms the block for both colors. A separate $5^3$ evolution keeps all paths. On 48 independently generated spacetime link fields, eight integer charges, and original, gauge-changed and doubled configurations, it ran 1,152 pairs of preparations. The maximum unit-charge loop error was $1.41\times10^{-15}$ or smaller. The gauge and doubling residuals were below $1.15\times10^{-14}$. These are numerical roundoff controls without sampling noise.

### An error budget for an experiment

If each probability estimate has absolute error at most $e$, the complex error in (1) is at most $32\sqrt2\,e$. For a unit signal and a disk of radius $r<1$ the maximum phase error is $\arcsin r$, by the tangent from the origin. A one-degree **single-phase** calibration therefore needs $e\le\sin(1^\circ)/(32\sqrt2)$ as a sufficient worst-case requirement, about $0.000386$. To bound the doubling defect from two measured phases, allow the error of the output plus twice the input error. For example, $0.2^\circ$ errors consume $0.6^\circ$ of that budget. No finite set of good readings certifies a uniform bound absent coverage and regularity assumptions.

## 3 · What the order test detects in color space

For two colors, the expectation of a unitary $W$ can lie strictly inside the disk. Decompose $Wc=z c+w$ with $w\perp c$. The loss of squared visibility is $1-|z|^2=\|w\|^2$. In a basis beginning with $c$, unitarity gives both off-diagonal entries modulus $\sqrt{1-|z|^2}$. Matrix multiplication gives

$$
 \boxed{|c^\dagger W^2c-z^2|=1-|z|^2.} \tag{2}
$$

It applies to a single repeat of the same unitary with the same initial probe. It need not hold after averaging over changing fields or an unobserved environment. It also fails as an equality in general higher color dimension, where Cauchy-Schwarz still gives an upper bound.

For $W=aI+i\,v\cdot\sigma\in SU(2)$ the three positive Pauli color probes give $z_j=a+i v_j$. Thus $\sum_j(1-|z_j|^2)=2|v|^2$. Perfect visibility on all three forces a scalar transport. Perfect visibility on one probe only says it is an eigenvector. Two different loops sharing an eigenline can still belong to a larger theory.

Take $X=(3I-4i\sigma_x)/5$ and $Y=(3I-4i\sigma_y)/5$ from the existing gauge-walk palette. The exact lattice calculation programs the ordered products on one accessible edge, keeping all other links trivial. This realizes the desired net matrix for a controlled comparison.

* For $X$ the three squared visibilities are $1,9/25,9/25$.
* On the $+Z$ color preparation, $XY$ gives $9/25-16i/25$ and $YX$ gives $9/25+16i/25$. The separation $32/25$ is a difference of **complex signals**, corresponding to $1/25$ in $p_{-Y}$.
* With Pauli vectors $v,w$, order exchange gives vector difference $-2v\times w$. The invariant $\tfrac12\operatorname{tr}(XYX^{-1}Y^{-1})=1-2|v\times w|^2$ is $113/625$ here.

**A false positive to avoid.** A three-edge loop with ordered transports $A=X,B=Y,C=X^\dagger Y^\dagger$ has $CBA=I$. Squaring its individual links gives half-trace $113/625$ even though the original loop is flat. Repeating the complete loop gives the identity. The triangle is a separate algebraic control. The native cubic walk uses the two six-hop routes above. The safe non-Abelian operation compares $W^2$ with the squared scalar reading, in a common source frame.

## 4 · The integer is an oriented flow

Let $\mathbb T=\mathbb R/\mathbb Z$ use shortest distance in turns. Given independent link phases $x_e$, take a continuous readout $F:\mathbb T^E\to\mathbb T$ in the product topology. Permit any index set. Assume

$$
 d(F(2x),2F(x))\le \eta<\tfrac12\qquad\text{at every }x.
$$

The film's `many_clocks` theorem supplies a **unique** finitely supported family of integers $n_e$ such that $d(F(x),\sum_e n_e x_e)\le\eta$ throughout. Integer descriptions of continuous characters are familiar from [Pontryagin duality](https://www.uni-muenster.de/AGKramer/LocallyCompactGroups24/LCG24-Chapter04.pdf#page=16). The useful feature here is the uniform error guarantee from one commutation test, with no assumption that $F$ is already a homomorphism.

For an oriented graph put $B_{ve}=+1$ at the head, $-1$ at the tail and zero elsewhere, adding both entries for self-loops. Apply a phase $t$ at vertex $v$ to the zero background. Require the calibrated response there to agree within $\eta$ with $q_v t$, where $q_v$ is a proposed integer endpoint charge. Restricting the predictor to this circle gives another candidate winding. Uniqueness on the circle forces

$$
 \boxed{\sum_e B_{ve}n_e=q_v\quad\text{exactly}.} \tag{3}
$$

This is `transport` in the [film extension](extensions/OrbitClock/PhaseTransport.lean). Even when the readout is inexact, the inferred integer balance is exact. The pure-gauge tests by themselves would not establish covariance at every background. The global doubling estimate controls departure from the predictor there.

* On a connected finite graph the total charge must vanish, unless an external reference or boundary is left out. Every cut enclosing net charge must meet a contributing link. A distant link with response uniformly near zero on its own input circle has zero predictor coefficient.
* A tree has unique flow for given balanced charges, determined by the cuts through its edges. On a graph with loops, subtracting two solutions leaves an integer circulation. For integer currents this decomposes into oriented cycles by following nonzero flow and subtracting closed walks. This explains the path choice in [the project's gauge dressing](GAUGE_DRESSED_MEASURE.md). A root-to-site path can change by a closed loop.
* For (1) the flow counts the links of $A$ forward and those of $B$ backward. The common endpoint charges cancel. A single charge requires an open line, a second charge, or an additional reference. With finite support, an isolated nonzero charge cannot be dressed to infinity using these inputs alone.
* Finite support at each resolution sets no bound on physical radius or how the number of links scales on refinement. A readout may retain small dependence on omitted links. A single long string is a counterexample to inferring microscopic locality.

The project already shows [a causal diamond can carry any group element](UnifiedTheory/Audit/CausalOrderGaugeUniversality.lean). Here the compact circle and response tests are additional information. Equation (3) is a kinematic law for the readout, akin to the label constraints of [gauge networks](https://www.its.caltech.edu/~matilde/GaugeNetworksJGP.pdf#page=10). Deriving dynamical Gauss operators, the action, Ward identities or the gauge group requires further input.

## 5 · Addition, multiplication, primes and a compulsory zero

A reproducible phase of unit modulus can be multiplied with another phase. With charges $m,n$, side-by-side multiplication gives $z^mz^n=z^{m+n}$, feeding one power into the other gives $(z^m)^n=z^{mn}$, and complex conjugation reverses sign. Copying each input when the other is at zero fixes both weights to one in the exact film test. Superposing **amplitudes** at the same destination has a different composition law.

### A symmetric phase for several paths

Suppose $k$ interchangeable path phases are inputs to one continuous phase. Assume the same uniform doubling test and require the output on $(t,\ldots,t)$ to track $qt$ within $\eta$. Equality of the single-input responses alone gives the same winding $m$ for each input. Thus $q=km$. Conversely $m\sum_i x_i$ realizes every such $q$. The [Lean result](extensions/OrbitClock/PhaseTransport.lean) `equal_paths` proves necessity. On a two-arm diamond the four link weights are $(m,m,n,n)$ and the net endpoint charge is $m+n$. The program checks 169 signed pairs.

**Two interchangeable paths cannot produce a globally defined charge-one mean phase.** There is an even simpler obstruction for a symmetric complex amplitude with exact diagonal covariance of odd charge. At $(t,t+1/2)$ swapping the paths is a simultaneous half-turn. Symmetry keeps the value fixed and covariance negates it. The amplitude must vanish. The $+Z$ port in (1) goes dark at precisely that relative phase. The other preparation gives $1/32$. The ordered, neutral relative phase remains well defined at the zero. The distinction explains how an actual interferometer can work even where an averaged phase fails.

### What a prime or a half-turn means in this model

If the available powers of a **common** unknown phase are $z^{q_i}$, they determine exactly $z^g$ with $g=\gcd_i|q_i|$ for any nonzero set of charges. Bézout gives the recovery rule. The residual ambiguity is multiplication by a $g$th root of unity. Prime factors tell us which rotations are invisible.

In the [gauge audit](scripts/gauge_dressed_measure_audit.py) the supplied integer units are $1,-4,2,-3,6$. Even without the unit probe, $\overline{z^2 z^{-3}}=z$ recovered the primitive phase to within $3.88\times10^{-15}$ in the walk. With only $2,6$ the sign stays invisible. Likewise a pair of tensor polarizations rotating by twice the screen angle has this half-turn blindness. These tests assume fixed relative orientation, calibrated reference phases and identical flux. They do not predict the particle charges or the value of a coupling.

A finite dyadic grid raises a second issue. Windings 1 and 65 agree at all 64 marks $j/64$, yet differ by half a turn at $1/128$. With exact data and $|q|\le Q$, $M>2Q$ equispaced samples suffice to disambiguate. For a difference of nonzero integral frequency below $M$, the average of the $M$ complex ratios is zero. This is a concrete version of the film's millionfold amplification.

### Where the backwards branch goes

The classical button is two-to-one. Pullback $f(t)\mapsto f(2t)$ on $L^2(\mathbb T)$ maps Fourier mode $|n\rangle$ to $|2n\rangle$. It preserves norms and misses all odd modes. A reversible way to retain both branches is the basis relabeling $|2n+b\rangle\mapsto|n\rangle\otimes|b\rangle$, $b\in\{0,1\}$, valid even for negative $n$. This concerns rotor Fourier modes. It does not implement arbitrary quantum state copying or evolve the original walk.

## 6 · The strongest dynamical restriction

Let $U:\mathbb R\times\mathbb T^I\to\mathbb T$ be jointly continuous with $U_0(x)=x_j$. Even if the input set is infinite, at **any one time** $t$ we have

$$
 \boxed{\sup_x d(U_t(x),x_j)\ \le\
 \sup_x d(U_t(2x),2U_t(x)).} \tag{4}
$$

There is no assumption that the test passed at intervening times. A uniform drift $U_t(x)=x_j+\omega t$ attains equality. If an apparatus subtracts that drift before applying the test, the result only constrains the residual relative to that reference. A one-degree global discrepancy permits at most a one-degree departure of that phase from its start at that time. Exact passage forces equality with the initial coordinate. Coordinate by coordinate the same restriction applies to an entire network.

**Proof.** At a right side of half a turn the conclusion holds by diameter. Otherwise use the film's unique finite predictor at the endpoint. Restrict the input to one circle $i$ and lift the resulting function of real time and unwrapped phase to the real line. Its increment from input 0 to input 1 is integer valued and continuous in time. It therefore stays equal to $1$ for $i=j$ and $0$ otherwise. At the endpoint the continuous relative lift to the predictor stays in a single interval of radius strictly less than $1/2$ about an integer. Its increment is an integer of absolute value less than one, hence zero. This fixes every coefficient. The Lean declarations `winding_along_time`, `phase_time` and `phase_time_exact` establish the uniform bound formulation directly from the original film theorem.

**How to falsify a proposed update.** One measured excursion of $17^\circ$ already forces some setting with doubling defect at least $17^\circ$ in this class. For a finite input torus, if $U_t$ has known Lipschitz constant $L$ in the maximum distance and the sampled settings form a mesh of covering radius $r$, the defect is at most the largest sampled defect plus $4Lr$. Each of its two terms contributes at most $2Lr$. Include the phase estimation error from §2. Without coverage the largest sampled value is a lower bound only.

### What survives for UnifiedTheory

A globally continuous path of phase readouts can transport information by breaking the test. Amplitude zeros can interrupt the phase description. Restricting the domain or using discrete updates changes the argument. Merely adding a variable while retaining the same global hypotheses on each fixed slice does not suffice. A momentum-dependent evolution can instead test a different symmetry on the enlarged state.

The project's [canonical clock lemma](UnifiedTheory/Audit/KFCausalCanonicalClockCharge.lean) says real clock translation **commutes** with charge rotation on the specified Hilbert space. It does not identify their generators. In the [two-polarization wave model](LOCAL_PHASE_ROTOR_WAVE_TEST.md), local screen rotations fix $D_x=|q_x|^2$. A loop of actual adjacent energy pulses has

$$
 [[h_{x-1},h_x],D_x]=\frac{2c^2}{a^2}q_x\cdot(q_x-q_{x-1}).
$$

I reran the independent polynomial calculation. This response can be nonzero. The rotor can label orientation while the energy dynamics carries the intensity.

For a **discrete** translation-invariant update on the infinite one-dimensional chain, one compact phase per site, exact doubling, finite range and a finite-range continuous inverse give integer Laurent polynomials $P(z)Q(z)=1$. The inverse commutes with doubling as well. Extreme exponents add in a product, so widths add and both are zero. Thus $P=\pm z^r$. Common-shift covariance selects the positive sign. Reflection symmetry further forces $r=0$.

Two components evade this scalar argument. The audited product

$$
 M(z)=\begin{pmatrix}1&z-1\\0&1\end{pmatrix}
       \begin{pmatrix}1&0\\1-z^{-1}&1\end{pmatrix}
$$

has determinant one, $M(1)=I$ and trace $z+z^{-1}$. Its eigenvalues suggest left and right movers. But $N=M(-1)+I\ne0$ and $N^2=0$, so the linearized powers grow linearly at the alternating mode. A dispersion curve alone misses the instability. Require a positive conserved norm and a test of the full propagator before interpreting such a pair as physical waves.

## 7 · Two rulers and a detector that can imitate geometry

### The full sphere calculation

The ordinary clock has one circle. The clock direction near a four-dimensional saddle has a choice of great circles through the pole. Use $q=(a,x,y,z)\in S^3$, $r^2=x^2+y^2+z^2$, $c=1+\lambda r^2/(r^2+s^2)$, $\lambda\ge0$, $s>0$. Fix both poles and otherwise set

$$
 U(q)=\left(a,\ r\,\frac{(cx,y,z)}{\|(cx,y,z)\|}\right),\qquad
 C=1+\frac{\lambda}{1+s^2}.
$$

The [new Lean proof](UnifiedTheory/Audit/SphereClockMinimax.lean) gives the exact best possible worst angular mismatch over **all** angle-preserving maps of the four-coordinate sphere,

$$
 R=\arcsin\frac{C-1}{C+1}.
$$

With $p=1/\sqrt{1+C}$ and $w=\sqrt C\,p$, the two points $(0,p,\pm w,0)$ map to $(0,w,\pm p,0)$. Their separation changes from $90^\circ+R$ to $90^\circ-R$. Each rigid motion preserves the original separation, so one point must miss by at least $R$. For the upper bound, the angle between a vector and its stretched direction has sine at most $(c-1)/(c+1)$. This follows by maximizing over the transverse-to-axial ratio, with equality at $\sqrt c$. Adding the same scalar coordinate can only decrease this angle. The identity attains the bound.

At $\lambda=s=1/8$, $C=73/65$. The separation goes from $93.32336^\circ$ to $86.67664^\circ$. The exact $R=\arcsin(4/69)$ supersedes the earlier weaker bound in [One button on the sphere](ONE_BUTTON_SPHERE.md). The separate SphereCalibration calculation bounds the maximum disagreement with quaternion squaring between $0.252505299942^\circ$ and $0.252505299943^\circ$. I reran its rational certificate. The analytic reduction of that second maximum remains a written argument. There is no conflict with the film's one-degree guarantee on a circle.

### The same data can come from a noisy detector

On the equator model the direction as a pure two-level polarization $\rho(u)=(I+\sigma\cdot u)/2$. The three Pauli coordinates could be [pseudospin](https://www.nature.com/articles/s41467-024-47976-0). Identifying them with physical spin or a spacetime conormal would require a separate model. Define $D=\operatorname{diag}(C,1,1)$ and $b_C(u)=Du/\|Du\|$.

A fixed, trace-preserving dephasing channel

$$
 \Phi_h(\rho)=\frac{1+h}{2}\rho+\frac{1-h}{2}\sigma_x\rho\sigma_x
$$

acts on Bloch vectors as $(x,y,z)\mapsto(x,hy,hz)$. Set $h=1/C=65/73$. After normalizing the observed vector, its direction agrees with the stretched frame **at every input**. The raw purity falls as low as $(1+C^{-2})/2=4777/5329$. In fact an affine channel matching all those directions must act as $\alpha D$. Comparing opposite inputs on every axis kills its offset and forces diagonal columns. Pairwise sums of axes then give one common factor. Positivity requires $0<\alpha\le1/C$. No such channel can retain greater transverse purity than the example.

### Sharp test with raw states

For fixed deterministic qubit channels, let $v=C^{1/3}$ and $S=v^4+v^2+1$. With trace distance $\frac12\|\rho-\tau\|_1$, the optimal worst raw-state mismatch is

$$
 \boxed{\inf_\Phi\ \sup_{|u|=1}
 \tfrac12\|\Phi(\rho(u))-\rho(b_C(u))\|_1
 =\frac{v^2-1}{2\sqrt S}=0.0223213971\ldots} \tag{5}
$$

The numerical value uses $73/65$. The optimum is $\Phi_{1/v}$, which keeps $0.9620482$ of each transverse component. Optimizing raw state error is a different task from matching directions exactly. For channel background see [Watrous, *The Theory of Quantum Information*](https://cs.uwaterloo.ca/~watrous/TQI/).

**Four inputs suffice to force the bound.** Put $p=1/\sqrt S$. Use $(\pm p,\pm\sqrt{1-p^2},0)$ with independent signs. The target first coordinate is $v^2x$. A linear trace-preserving state operation has affine first coordinate $kx+by+cz+t$. Values at the two axial ends give $k\le1$. Averaging the signed first-coordinate errors against the sign of $x$ leaves $(v^2-k)p$. Thus some absolute error is at least $(v^2-1)p$. Half the Euclidean Bloch distance equals trace distance by the two eigenvalues of the traceless difference. Equivalently, one of four **binary $+X$ outcome probabilities** must miss by the amount in (5). Full state tomography is unnecessary for this lower bound.

**Attainment.** Write $d=\sqrt{v^6 x^2+1-x^2}$ and $B=(v^2-1)^2/S$. The squared Bloch error $E$ of $\Phi_{1/v}$ obeys

$$
 E=x^2(v^3/d-1)^2+(1-x^2)(1/d-1/v)^2,\qquad
 B-E=\frac{(d-v)^2(2v^3-d)}{d\,v^2 S}\ge0.
$$

Here $1\le d\le v^3$. The [Lean proof](UnifiedTheory/Audit/WeylChannelMinimax.lean) treats a larger class of functions with just that affine first coordinate and slope bound. The density-matrix interpretation is written above. This excludes neither input-dependent apparatus nor postselection, misprepared inputs, a shared error in the analyzer or an additional system carrying the input label.

### Cross-checks in the project's propagation code

| Observable | Stretched Weyl frame | Isotropic frame and detector $\Phi_{1/C}$ |
|---|---:|---:|
| Unit polarization direction | $b_C(u)$ | $b_C(u)$ |
| Minimum raw purity | 1 | 0.89641584 |
| Axial band-speed coefficients | $(73/65,1,1)$ | $(1,1,1)$ |
| Tilted normalized $y$ reading, $a=0.005$ | 0.33999937 | 0.30273918 |

The audit uses 10,000 random directions plus the four compulsory inputs and three axes. Normalized component disagreement stays below $3.34\times10^{-16}$. It also tests 128 other random trace-preserving channels. The [tilted calculation](PACKET_WEYL_TILTED_CLOCK.md) uses $b=(0,0.34,0)$ and normalizes $\operatorname{tr}(\sigma_y H)/\operatorname{tr}(H)$ on the tilted spectral weight. The predicted limits are $0.34$ and $0.34/C$. Measuring independent energy gaps avoids the normalization ambiguity.

For the project's [two-sector lattice energy](HODGE_CHIRAL_CONE_SELECTION.md), a shared stretch costs zero relative energy to rounding. Stretching only one sector costs $0.0006040541$ per site at the specified $5^3$ settings, fixed lapse and zero shift. This comparison needs independent rods or another sector. A common coordinate change alone has no observable cost in such a comparison.

## 8 · The film's last experiment starts the reconstruction

The two probabilities give a complex point on the unit circle for a coherent Abelian loop. To run the film's detour tests, choose the intrinsic shortest-arc distance $d(z,w)=\arccos(\operatorname{Re}(z\bar w))/(2\pi)$. Every point sits on a shortest route from $z$ to $-z$. Among three flags, two lie along one semicircle and can be visited in order. The program checked all 7,770 triples of 37 marks at a fixed start. The continuum proof is the two-semicircle argument.

* The straight Euclidean distance between the very same points fails the first test. Going from 1 through $i$ to $-1$ costs $2\sqrt2$ instead of 2.
* A round $S^3$ passes the one-stop test. Three equatorial flags $120^\circ$ apart force an extra third of a turn whichever pair one visits. The second test fails.
* The full film proof goes in the other direction. Its connected metric hypotheses force the circle. In the operator formulation a known topological conjugacy to doubling fixes calibration up to orientation. Two preimages alone do not certify that conjugacy. The actual walk uses a chosen phase convention. Inferring its metric from independently measured travel costs would be stronger.

The [light-cone work](INTRINSIC_LIGHT_CONE.md) and [scalar recovery calculation](SCALAR_CLOCK_VOLUME.md) face another version of the ruler problem. In a regular stationary patch, given the appropriate band Gram matrix $A$ after removing common tilt, $d=\sqrt{\det A}=N^3/V$. A separately calibrated canonical scalar response $\chi=V/N$ supplies $\mathcal V=NV=d\chi^2$. A free physical field normalization leaves a scale ambiguity. Two existing examples have the same normalized propagation and four-volume densities differing by a factor of **65,536**. No choice of integer winding alone removes it.

## 9 · Back to the four-sphere. Can the clock keep ticking?

Here the issue is a **field over a history**, different from §6 where the input was a configuration of phases. Take as a hypothesis [item 2 of the OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/build/X-head.tex#L32-L49). The indicated smooth homotopy four-spheres require both a one-handle and a three-handle in every handle presentation. Use the project's compact history $H$ obtained by removing two coordinate ball interiors, with the two $S^3$ boundaries designated incoming and outgoing. This is a conditional mathematical test of the project. No claim that nature realizes this history is needed.

### Case A · A single global hand

Removing the two balls leaves $\pi_1(H)=0$ by van Kampen, since gluing each ball back uses a simply connected collar. Every continuous reading $\theta:H\to\mathbb T$ therefore lifts to a real function $f$ by [the covering-space lifting criterion, Hatcher 1.33](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=35). The declaration `global_unwrap` proves the continuous lift given those topological hypotheses. Smoothness follows in local inverse charts. Different branches differ by a constant integer. So the differential and Hessian at a critical point, and hence its Morse index, survive unwrapping. Even an arbitrary number of complete turns between the collars changes none of this.

Take a smooth Morse phase increasing in a normal time coordinate on each collar and constant on its slices. Cap the lift with one minimum and one maximum. The absolute values at the ends can be different integer lifts of the same phase. In [the handle count](SCALAR_CLOCK_VOLUME.md), a tree of one-handles connecting the zero-handles can be absorbed into a ball. At least one further one-handle must remain. The dual argument applies at the other end. With interior counts $n_j$, Euler characteristic two then gives

$$
 n_1\ge n_0+1,\quad n_3\ge n_4+1,\quad
 n_2=n_1+n_3-n_0-n_4\ge2 .
$$

**At least four saddle points remain for this periodic clock.** Degenerate critical sets are outside the count. A smooth everywhere regular scalar clock with these collars is also excluded, since an everywhere regular clock has no degenerate critical points. Zeros of a complex amplitude where phase ceases to exist, or changing the underlying domain, change the question.

There is a useful test for an entire bank of hands. Each smooth global phase $\theta_i$ unwraps. Any finite integer combination has real lift $\sum_i n_i f_i$. Whenever that combined phase has the stated collars and Morse regularity it faces the same bound, even if the individual hands stall at different places. A general smooth global phase faces it too. A purely continuous approximation theorem supplies no control of derivatives or individual critical locations.

### Case B · Keep a nonzero local rate and allow path dependence

**Proposed circulation bound.** Equip $H$ with any auxiliary smooth Riemannian metric $h$ for lengths and norms. Take a smooth real one-form $\alpha$ in turns, nowhere zero, whose metric dual points strictly inward on the incoming boundary and strictly outward on the outgoing boundary. It may be a local clock increment with no global phase primitive. Put $m=\min_H|\alpha|_h>0$ and $M=\max_H|\alpha|_h$. Then

$$
 \boxed{\sup_{\gamma}\frac{|\oint_\gamma\alpha|}{\operatorname{length}_h(\gamma)}
          \ \ge\ m .} \tag{6}
$$

Curves here are nonconstant closed piecewise smooth paths in $H$. Every one is contractible. For **unit** $\alpha$ the supremum is exactly one by the pointwise upper bound. This is an unwrapped integral. There is no claim of a closed trajectory, a shortest witness, a local curvature threshold, or a closed timelike curve.

**Flow argument.** Let $X=\alpha^\sharp/|\alpha|_h$. If every forward orbit exited through the outgoing boundary, the exit time would be continuous and locally smooth by transversality, including at the exit boundary. Compactness would bound it uniformly. A backward orbit could then never remain inside for longer than this bound. Every point would have a unique incoming intersection. Following the flow from the incoming boundary, rescaling each travel time to $[0,1]$, gives a smooth product with smooth inverse by the same transverse hitting-time argument. Capping that product gives a handle presentation with just a minimum and maximum, contradicting the input. Thus a forward orbit stays inside for arbitrarily long unit-speed runs.

Along a run of length $T$, the integral is at least $mT$. Close it by any return path of length at most $D$, where $D$ is a fixed number larger than the intrinsic diameter. That path contributes at least $-MD$. For long runs with positive numerator,

$$
 \frac{\oint\alpha}{\operatorname{length}}\ge
 \frac{mT-MD}{T+D}\longrightarrow m .
$$

For $0<\epsilon<m$, a sufficient length is $T\ge (M+m-\epsilon)D/\epsilon$. The declaration `circulation` checks this last estimate assuming the path bounds. The flow and handle arguments are written mathematics.

**Relation to Lorentzian geometry.** The flow argument has a classical antecedent in [Borde's version of Geroch's product theorem, Theorem 1](https://arxiv.org/pdf/gr-qc/9406053#page=19). If the *entire* history also carries a regular time-oriented causally compact interpolating spacetime with spacelike ends as there, absence of closed timelike curves forces a smooth product, even if the ends have the same topology. Our circulation estimate uses only an auxiliary positive metric and the transverse increment. Its return paths need not be causal. The [earlier saddle model](MORSE_NULL_ENERGY.md) excises critical points from the regular Lorentzian region, so those regularity and compactness hypotheses cannot simply be imported there.

**Why the film's button matters.** For any smooth real $g$, the integral of $dg$ around each closed path vanishes. Consequently $\|\alpha-dg\|_\infty\ge m$. For a unit rate even the best uniform fit by an exact rate has error one, attained by the constant clock. The same applies to the differential of any smooth global periodic phase here. More generally, $d\alpha$ cannot vanish identically. Stokes' theorem makes the integrated discrepancy a flux through a filling disk. A charged model $\alpha=df-qA$ with a globally defined Abelian potential has $d\alpha=-q\,dA$. That offers a mechanism to test. Identifying the connection with electromagnetism remains a separate physical question.

The long-loop estimate gives some integral above half a turn. Round the corners with arbitrarily small change to that integral. A smooth contraction, reversed, sweeps continuously from zero to that integral. One intermediate loop must show exactly half a turn and a unit phase of $-1$. The declaration `half_turn_sweep` checks the intermediate-value step. A full turn could look like zero if one compared just the two endpoints. Following the entire family permits unwrapping. Repeated traversals can also magnify small discrepancies. The stronger content of (6) is the bound **per unit length**.

### A control that prevents overinterpretation

On the **ordinary** product $S^3\times[0,1]$, $du$ gives a regular clock with zero circulation. But it can also support the following circulating example. Use the unit product metric, $z\in S^3\subset\mathbb C^2$, and let $\lambda$ be the metric dual of $iz$. Take a smooth bump $0\le b(u)\le1$ equal to zero near the ends and one at the middle. Set

$$
 \alpha=\frac{(1-b)\,du+b\,\lambda}{2\pi}.
$$

Its minimum norm is $1/(2\pi\sqrt2)$. The middle contains a trapped Hopf circle of mean $1/(2\pi)$. At that height take $z=(\sin r\,e^{it},\cos r)$ with $0\le t\le2\pi$. The integral is $\sin^2 r$. The exact symbolic control gives signals $1,i,-1,1$ as $r$ moves through $0,\pi/6,\pi/4,\pi/2$. On the ordinary product, circulation is optional. On the stipulated nonproduct history it is forced if the smooth rate remains nonzero with the prescribed boundary behavior. A detected flux by itself cannot identify the history.

### What four sites of this same walk measure

There is a more direct experiment than programming a complete matrix on one edge. Suppose, **as a testable coupling assumption**, that each oriented scalar link is $\exp(2\pi i\int_e\alpha)$ for a smooth spacetime one-form $\alpha$ in turns. Use equal coordinate spacing $h$ on the three spatial moves and the temporal move. Let $F=d\alpha$ with $F_{xj}=\partial_x\alpha_j-\partial_j\alpha_x$.

Observe all four destinations $(0,2s,2r)$ in lattice units with $s,r=\pm1$. The spin algebra of §2 changes only by an overall output spin choice and a relative sign $r$. In fact, for initial $x$ sign $k=\pm1$, the surviving output row multiplied by eight is $(1,1)$ for $k=1$ and $r(1,-1)$ for $k=-1$. The output is in the $Z$ eigenstate of sign $r$. Thus each phase is the measured complex expression in (1) multiplied by $r$. The exact symbolic audit checks all eight rows. These sites are bins in one position histogram for each source spin.

The routes share the last $y,z,t$ moves. Cancel that tail and traverse the second path backwards. The resulting loop bounds a strip extending from $x=-h$ to $x=h$ along the three successive moves $s\,y,r\,z,t$. There are six oriented elementary squares. By Stokes' theorem, for constant $F$ the unwrapped phase $w_{sr}$ is exactly

$
 w_{sr}=2h^2(sF_{xy}+rF_{xz}+F_{xt}).
$

Hence the four signed sums

$
 \frac1{8h^2}\sum_{s,r=\pm1}(s,r,1,sr)\,w_{sr}
       =(F_{xy},F_{xz},F_{xt},0) . \tag{7}
$

In particular the common average isolates the space-time component. The fourth combination must vanish for a constant field. A discrepancy can diagnose spatial variation or calibration failure. The measurement is invariant under $\alpha\mapsto\alpha+dg$.

Three safeguards matter.

* **Branches.** If all three component magnitudes are bounded by $B$ on the strip and $6Bh^2<1/2$, the principal phase gives the unwrapped answer. Otherwise follow a continuous sweep from zero or supply independent branch information.
* **Resolution.** If each component is $L$-Lipschitz in the chart, every point on the strip is at distance at most $2h$ from the origin. The error per reconstructed component is at most $6Lh+\delta/(2h^2)$ for phase errors bounded by $\delta$ turns, assuming correct branches. This follows by integrating each variation over area $6h^2$ and summing the four errors in (7). At fixed nonzero noise and $L>0$ the bound is minimized at $h=(\delta/(6L))^{1/3}$ subject to the branch and chart restrictions. Finer sampling can amplify noise.
* **Blindness.** $F_{yz}=0.7$ generated by $\alpha=0.7y\,dz$ gives **zero** through all four strips. Pure $yt$ or $zt$ flux is invisible too. A cyclic change of the ordered walk and spin axes would supply the complementary strips, if that control is available. No detection of all six components is assumed.

**Direct experiment.** I integrated the supplied fields on links and ran the complete walk for seven more pairs of spin preparations. For constant inputs the recovered $(xy,xz,xt)$ components were $(0.17,-0.255,0.135)$. For $\alpha_j=x(c_j+\sum_k G_{jk}u_k)$, $u=(y,z,t)$, $j=y,z,t$ and $\alpha_x=0$, the exact correction to (7) at the origin is $h(G_{ty},G_{tz},\operatorname{tr}(G)/2,G_{zy})$. The [program](scripts/clock_film_unifiedtheory.py) verifies the corresponding complex signals before extracting the angles.

| Spacing $h$ | Largest component error | Fourth combination |
|---:|---:|---:|
| 1/4 | 0.030000 | 0.02000 |
| 1/8 | 0.015000 | 0.01000 |
| 1/16 | 0.007500 | 0.00500 |
| 1/32 | 0.003750 | 0.00250 |
| 1/64 | 0.001875 | 0.00125 |

The pure $yz$ control left a maximum residual below $3\times10^{-16}$. Equation (7) measures the curl of a *supplied* increment locally. Equation (6) concerns possibly long loops. Recovering the latter from curvature would require orientable fillings, coverage of their tangent planes and controlled accumulated error. The four sites alone do not certify integrability.

### What the four-sphere result contributes to the other tests

The [Weyl response calculation](WEYL_CLOCK_SADDLE.md) studies small surrounding three-spheres, where an index-$j$ clock direction has degree $(-1)^j$. The [two-direction argument](ONE_BUTTON_SPHERE.md) then applies **if** two such directions can be tuned independently over full spheres and merged continuously with odd degree on each axis. With degree-two buttons a signed mismatch of $180^\circ$ is forced somewhere. Even after identifying opposite signs, surjectivity of the relative quaternion gives a $90^\circ$ discrepancy of axes at another setting. The physical ability to merge directions this way is unestablished. This topological argument remains separate from the explicit two-color calculation and the equatorial detector model.

## 10 · What to measure next, and what was checked

1. **Calibrate a loop.** Use the two spin settings at one destination. Record both probabilities and visibility before normalizing. Vary the common Abelian link continuously, reverse it and double it. Use three color preparations and complete ordered products when testing matrix transport.
2. **Try to disprove the clock model.** Compare the largest observed phase excursion with an upper bound on the global doubling defect. A single excursion exceeding that bound excludes the continuous phase model of §6. A finite sample without a regularity bound cannot do this.
3. **Distinguish a frame from its detector.** Test the four binary probabilities in §7, then independent band gaps and the tilted response. Retain the scalar calibration for volume. Agreement of direction-only data cannot select the frame.
4. **Test integrability independently.** In a model that supplies an actual rate field, compare the minimum rate to unwrapped circulation per length. Follow nested or contracting loops to avoid losing integer turns. The four-site experiment recovers three components of the curl for a prescribed link coupling. Relating that transport to a spacetime rate field, proving access to the required paths and controlling continuum errors are the missing physical steps.

| Evidence | Scope |
|---|---|
| Original OrbitCore replay | 223 original reports matched under Lean 4.34.1. |
| [PhaseTransport](extensions/OrbitClock/PhaseTransport.lean) | 13 additional reports under the film toolchain, including integer balance, symmetric paths, time, a global lift and two conditional estimates. |
| [FilmWalkLoop](UnifiedTheory/Audit/FilmWalkLoop.lean) | 12 reports under Lean 4.28.0 on the selected spin products, scalar reconstruction and related algebra. |
| [SphereClockMinimax](UnifiedTheory/Audit/SphereClockMinimax.lean) | 13 reports on the global sharp rigid fit. |
| [WeylChannelMinimax](UnifiedTheory/Audit/WeylChannelMinimax.lean) | 11 reports on the optimal affine-coordinate bound and its witness. |
| [Python audit](scripts/clock_film_unifiedtheory.py) | Exact symbolic controls, finite walks, independent random trials, project propagation code and a product-cylinder example. All data are generated inside models. |
| SphereCalibration replay | The rational certificate matched and all 1,092 quaternion settings passed. The general two-direction topology and the continuum flow proof above remain written arguments. |

The 49 new Lean declarations in the reports use only the standard axioms listed in the package. No claim of a machine-checked four-manifold theorem, a new particle spectrum or a verified theory of gravity is made. The original film and its proofs are unchanged.
