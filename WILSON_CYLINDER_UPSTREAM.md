# Three Wilson cylinders from a reflected pair of local plaquettes

1 January 2027 · Analytic argument for review · [Three-cylinder theorem](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume) · [Local clock comparison](WILSON_LOCAL_CLOCK.md) · [Vacuum scalar audit](WILSON_BOX_UV_AUDIT.md)

The exact finite estimate below tests the **same bounded function of one plaquette at two reflected locations**. It allows the time extension to be inserted in one piece or in microscopic increments. It does require intermediate Wilson graphs with partially connected layers. The upper estimate needed on those graphs is open. A separate calculation in §4 bounds the part of a vacuum scalar coming from a common local positive precision matrix.

## 1. Scales and the finite estimate

Fix the retained period $P$, its mesh denominator $D$ and $b=C.\mathrm{beta}(N,p)$ from that same retained pair. Write $L=PD$ and use original probability Haar Wilson weights $e^{-b\,\mathrm{price}}$. Let $Z(s)$ have spatial sides $L$ in ticks and time length $sD$. Use
$$
 V=1-\frac{Z(P+2)^2}{Z(P)Z(P+4)},\qquad
 \mathscr D=\log Z(P)-2\log Z(P+2)+\log Z(P+4)=-\log(1-V).
$$
All sectors enter. No absolute pressure accuracy is needed.

Partition $2D$ into $r$ positive integer lengths $k_i$. In the experiment below there are $M=9rL^3$ successive changes of a single face in one half of a reflected integral. At change $j$ omit the face and its reflection, leaving every other current factor in place. Denote their two prices by $p_0,p_1$. For real $t$ restore on each face the positive factor $1+e^{t-bp_a}$. In this normalized measure let
$$
  g_t(p)=\frac{e^{t-bp}}{1+e^{t-bp}},\qquad
  I_j=\int_{\mathbb R}\operatorname{Cov}_{j,t}(g_t(p_0),g_t(p_1))\,dt ,
  \qquad \bar I=M^{-1}\sum_{j=1}^M I_j .
$$
Each covariance is nonnegative. Then
$$
                      \boxed{V\le 486\,r^2 P^6 D^6\,\bar I.}                \tag{1}
$$
There is no multiplicative cost $e^{O(b)}$ or $b^2$. The integration in $t$ is essential in this version. A compact parameter alternative appears below.

**Construction.** Write $T$ for the symmetric Wilson tick with half the spatial action on each end. Start with the positive kernel $T^{L/2}$ on the bounding cuts. To change a current power $T^s$ to $T^{s+k_i}$, select a tick at the middle, leaving $\lfloor(s-1)/2\rfloor$ and $\lceil(s-1)/2\rceil$ untouched ticks on the two sides. Between its cuts $X,Y$ prepare a separate open chain of $k_i$ new spatial slices with full spatial weights and $k_i-1$ ordinary internal temporal connections. Give each new link independent prior Haar. Prepare independent Haar temporal connectors from $X$ to the first new slice and from the last to $Y$, retaining the old direct connectors for now.

At first the open chain integrates to a positive scalar independent of $X,Y$. In any order remove the $3L^3$ direct temporal faces and add the $6L^3$ temporal faces at the two new attachments, one face at a time. At completion the old connectors integrate to one, and the original half weights on $X,Y$ and full weights on the new slices give exactly $T^{s+k_i}$. One may alternate the removals and attachments spatially. All faces have four links. Taking a second copy reversed in time and gluing the bounding cuts gives the reflected measure just specified. At intermediate stages the time graph can have two paths between $X,Y$. In particular these are not the homogeneous measurement cube. In the base time coordinate the two marked rows are separated by order $L/2$ through either bounding cut even if the new paths offer shortcuts.

## 2. Exact cost per change

Use real Hilbert–Schmidt inner products of the half kernels. Initial and final normalized kernels have inner product
$$
      \frac{\langle T^{L/2},T^{L/2+2D}\rangle}
           {\|T^{L/2}\|_2\|T^{L/2+2D}\|_2}=\sqrt{1-V}
$$
by cyclic integration. Pointwise positivity and symmetry suffice. No fractional transfer powers occur. Adding a detached chain leaves the normalized kernel unchanged.

For one change let $A,B$ be the half kernels with the face absent and present in either order of traversal, always naming the absent one $A$. Write $c=\langle A,B\rangle/(\|A\|_2\|B\|_2)=\cos\theta$, $0\le\theta<\pi/2$. Restoring both mixed factors gives the squared norm of $A+e^t B$. Keep the two Bernoulli indicators of choosing the present term. Their joint weights in order $00,01,10,11$ are
$$
                       1,\quad c h,\quad c h,\quad h^2,
          \qquad h=e^t\|B\|_2/\|A\|_2 .
$$
Given the link fields they are independent with conditional probabilities $g_t(p_a)$. Hence the desired covariance is exactly the indicator covariance, given by
$$
 C(t)=\frac{1-c^2}{4(\cosh(\log h)+c)^2}.
$$
In particular translating $t$ by the unknown log norm ratio costs nothing. The substitution $v=\tanh((\log h)/2)$ gives $\int_{\mathbb R}du/(\cosh u+c)=2\theta/\sin\theta$. Differentiating in $c$ gives
$$
      \int\sqrt{C(t)}\,dt=\theta,\qquad
      I_j=\frac{1-\theta\cot\theta}{2}\ge \frac{\theta^2}{6},
$$
with continuous values at zero. The inequality follows from $\sin\theta-\theta\cos\theta=\int_0^\theta u\sin u\,du$ and concavity of sine. The spherical triangle inequality through the successive normalized kernels yields
$$
              \arcsin\sqrt V\le\sum_j\theta_j
                \le\sqrt{6M\sum_j I_j},
$$
proving (1). Alternatively, since $0\le\mathrm{price}\le2$, $b\ge0$, the maximizing $t=\log(\|A\|_2/\|B\|_2)$ belongs to $[0,2b]$. The maximum covariance is $\tfrac14\tan^2(\theta/2)$. Thus one may replace $6I_j$ in the angle-square bound by $16\sup_{0\le t\le2b} C(t)$.

**Only ordinary face weights.** In the reflected graph with the two faces omitted, put $H_a=e^{-bp_a}$. The three integrals with zero, one and two faces restored are $\|A\|_2^2,\langle A,B\rangle,\|B\|_2^2$. Hence
$$
       J_j=\frac{\operatorname{Cov}(H_0,H_1)}{\mathbb E[H_0H_1]}
          =\sin^2\theta_j,\qquad V\le M\sum_j J_j .
$$
Indeed the distance between the orthogonal rank-one projectors onto two normalized kernels, in Hilbert–Schmidt norm divided by $\sqrt2$, is the sine of their angle. Use its triangle inequality and Cauchy–Schwarz. This formulation only switches faces on or off. It retains the local denominator exactly. Bounding it below by $e^{-4b}$ would impose an extra mesh power at logarithmic running.

**Precise comparison with the physical target.** Take $r=D$ and $k_i=2$. It suffices for every $0<E<a$ to find cofinal retained pairs, in period-then-mesh order, with $486 P^6 D^8\bar I\le e^{-EP}$. Arbitrary fixed polynomial losses in $P$ are harmless if a strictly larger exponential rate is available. With one insertion $r=1$ the power is only $D^6$. The graphs and hence the covariances change. Under the hypotheses of [WilsonCylinderFloor](external/yang_mills/ThreeReadings/WilsonCylinderFloor.lean) a support point of mass $m$ conversely forces, for every $E>m$, eventually
$$
                 \bar I>\frac{e^{-EP}}{486\,r^2P^6D^6}                       \tag{2}
$$
for every choice of stages and order. Thus applying a putative uniform bulk estimate of order $D^{-8}$ even to the long single insertion at each fixed $P$ would contradict nontriviality. In that geometry the two attachment surfaces can carry their own response. Equation (2) isolates a concrete failure of extrapolating a bulk scaling law through the attachment.

## 3. What the pinned upstream construction gives

Paths refer to the [local upstream revision](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM). These are checks of the interfaces, not a new Lean build.

* `Wilson/Law.lean` and `Source/Construction.lean` use $e^{-b\,\mathrm{energy}}$ against probability Haar, with $b=C.\mathrm{path}.\beta(N,p,N)$. At the defining $SU(2)$ price, each plaquette is $1-\operatorname{Re}U_f$ in scalar quaternion convention. Subtracting the constant one in the exponent changes $\log Z(s)$ by a linear term in $s$ and translates the local mixing parameter. `RG/History.lean` gives the exact push and `partition_eq` on the schedule's cubes. The shared item in `Selected.path_shared` is the path. The scalar, activities and bare coefficient have period indices. The schedule uses sides $P D_i$ at level $i$ and odd blocks. Varying the retained period changes all four sides and can change $b$. The middle cylinder with time $P+2$ is not even a scheduled period since periods are multiples of four.
* `SectorNext/VACUUM_NORMALIZATION/Composition.lean` identifies the jump as the coarser scalar minus the finer scalar, equal to the log push of the stripped density at identity. The fine scalar is zero. Thus on an available history $\log Z$ is the sum of jumps **plus** the log bottom stripped partition. `FullVolume/Scalar.lean` gives a positive mesh-uniform lower bound for the stripped partition at fixed level and period, while the unstripped partition vanishes. The lower bound can deteriorate exponentially in the level volume. Separate volume estimates do not bound $\mathscr D$. Even if compatible cylinder histories were supplied, the requisite comparison involves the second differences of the jumps and the bottom term at common $b$.
* `FullVolume/Discrete.lean` defines `FixedBounds`, and `FullVolume/Literal.lean` proves `genuine` for the constructed run. It gives bounds for fixed registered tokens and fixed difference lists at separated positions, uniform over periods for late meshes. Its conclusion is a bound by $B$, with no exponential dependence on separation. The indicators in §2 depend on the bare coefficient and on a locally modified graph. At a partially attached row their laws are outside this conclusion. `EveryPhase/Implement.lean`, `Force.conserve`, is a distributional identity for the reconstructed stress tensor. It does not identify this finite plaquette variation with that stress tensor or provide a finite-distance covariance rate. `Extraction/Patch.lean` gives room for compact supports and exclusion of periodic coincidences. This addresses the seam of a fixed test, not the change in the law when a full extra layer is attached.

Thus the missing input in the local formulation is an upper bound on a **connected** response at the indicated scales, even after using only identical reflected changes and averaging over the order. Estimate (1) is unconditional at finite cutoff. No such uniform upper bound is asserted.

## 4. A part of the vacuum calculation that does have a rate

The free determinant in `SectorNext/VACUUM_NORMALIZATION/Ledger.lean`, `office`, enters with sign $-\tfrac12\log\det B_0$. Its interacting remainder $-z$ has a separate absolute volume bound there, subject to that theorem's inputs. `Etch.lean` gives local log expansions for a positive precision under band and locality conditions. Here is a version adapted to three different time lengths and allowing a growing condition number.

At level $i$ suppose the three real symmetric precision matrices are periodizations of a common time-translation-invariant stencil with identical spatial torus, at most $d_i$ coordinates per site, and time jumps at most $R_i\ge1$ ticks. Suppose their spectra lie in $[\eta_i,B_i]$ with $0<\eta_i<B_i$. Put
$$
 \rho_i=\frac{\sqrt{B_i}-\sqrt{\eta_i}}{\sqrt{B_i}+\sqrt{\eta_i}},
 \qquad K_i=\lceil PD_i/R_i\rceil.
$$
For $\Delta F=F(P)-2F(P+2)+F(P+4)$ one has
$$
 \left|\Delta\left(-\tfrac12\log\det A_i\right)\right|
 \le 4(P+2)P^3d_iD_i^4\,
            \frac{\rho_i^{K_i}}{K_i(1-\rho_i)} .                             \tag{3}
$$
Indeed scale the spectral interval to $[-1,1]$ with coordinate $y$. The scalar logarithm there is a constant plus $2\sum_{k\ge1}(-1)^{k-1}\rho_i^k T_k(y)/k$ by factoring $1+2\rho_i\cos u+\rho_i^2$ at $y=\cos u$. Traces of polynomials of degree below $K_i$ are linear in the time length. Every diagonal walk in that range has zero time winding and the same weight per starting layer. Truncate at $K_i-1$, use $|T_k|\le1$, and sum the absolute trace errors with coefficients $1,2,1$. This proves (3).

For instance, if $d_i$ and $B_i/\eta_i$ are bounded by powers of $D_i$ up to a common constant and $R_i\sqrt{B_i/\eta_i}\le C D_i^{1-\delta}$ for fixed $\delta>0$, the sum of (3) over every available level is $O(e^{-cP})$ uniformly in depth for some $c>0$. Indeed $-\log\rho_i\ge 2\sqrt{\eta_i/B_i}$ and $D_i\ge3^i$. This suppresses all polynomial factors after reserving half the exponential. These common-stencil hypotheses are conditional. Even when met they only pay for this determinant. One would still need the cylinder comparison for the interacting remainders and bottom densities, or the direct local estimate of §2.
