# A clock from freely fluctuating shapes

**21 December follow-up.** [Two conserved currents can confine a shape clock](CONSERVED_FLUX_SHAPES.md) derives a smooth shape weight from a displaced oscillator in a prepared electric sector. The study tests finite-step winding changes, the eight-hop preference and the recalibrated square gap. The original zero-winding vacuum cannot load those currents through square moves.

18 December 2026 · UnifiedTheory · [Program](scripts/free_shape_bridge.py) · [Numerical record](data/free_shape_bridge.json) · [Chain experiment](experiments/clock_flux/BridgeButtons.lean)

**Can the chain in the film be read without building a sequence of preferred bends?** Yes, in a specified statistical model. Return to the original real Gaussian overlap and balanced oscillator exchange. Integrate over **every** intermediate shape on a closed link. At every even length $M\ge4$, pairs of distinct dials one step apart have the largest mean alignment. The separation from every other pair is greatest at **eight hops**. This is a statement about the expected score per accepted loop. Sampling cost and the best estimator are different questions.

This has three consequences for the theory.

* The measurement supplies the adjacency relation used by the other workstream's mirror theorem. There is no preferred zero in that relation.
* The first angular preference is enough to generate the earlier spatial square energy. It gives an explicit relation between link length and time resolution. The same leading correction survives.
* The unbounded model pays for this freedom. The midpoint moves out to distances of order $\sqrt M$, even if the angle is held fixed or strongly reweighted. A hard radius bound works too, with a substantially different clock. It separates two proposed microscopic exchanges that had looked interchangeable on selected paths.

**Scope.** This is a classical Euclidean integral over link shapes. The common endpoint, the measure, the power three of the scalar overlap, the balanced coupling, the circle readouts and the spatial graph are inputs. A link is sampled once for all incident faces in a slice. The shapes stay fixed during each auxiliary oscillator trace. Nothing here proves that freely moving quantum markers have this dynamics. The [previous mobility obstruction](MOVING_MARKER_QUANTA.md) still applies to its model.

## 1 · What we kept from the film and the two workstreams

In [the film analysis](CLOCK_FILM_UNIFIEDTHEORY.md) the two-point test detects a failure of rigidity. Changing the separation from about $93.32^\circ$ to $86.68^\circ$ forces a miss of at least $3.32^\circ$ on one point under a common rigid correction. A second idea in the film is to compare the responses of integer winding dials. Here we ask which pairs agree most often when **the shapes themselves supply the input angle**. A single loop angle hides much of the deformation. Sections 5 and 6 measure what it hides.

The [winding selector](WINDING_SELECTOR.md) and [force contact](FORCE_CONTACT.md) used carefully chosen paths and a change of local angular order. We can drop those ingredients by changing the ensemble and using an earlier exchange. We retain the [real Gaussian marker](SHAPE_CLOCK_CONNECTION.md) and [balanced position and momentum coupling](SHAPE_OSCILLATOR_EXCHANGE.md). Its polar rotation is the one in the real first-excitation overlap $D=h^2R$. This choice has a symmetry justification within the earlier class of quadratic interactions. The scalar energy still attains its minimum at complete collapse. Integrating the measure gives a different question from minimizing the energy.

Let $z,w$ be unit disk coordinates on the hyperbolic plane of determinant-one shapes. Write $A_z=1-|z|^2$ and use curvature $-1$. Set

$$
 d\mu(z)=\frac{d^2z}{\pi A_z^2},\quad
 h(z,w)=\frac{\sqrt{A_z A_w}}{|1-z\bar w|}=\operatorname{sech}(d(z,w)/2),
 \qquad U(z,w)=\frac{|1-z\bar w|}{1-z\bar w}.
 \tag{1}
$$

Here the first argument is the source in a path product. The reverse orientation conjugates the phase. Up to endpoint frame rotations, this is precisely the original Gaussian rotation. The calculation checked 512 complete loops with triangular laboratory frames, including the endpoint change of gauge. The maximum complex discrepancy was below $1.3\,10^{-14}$.

Fix $z_0=z_M=o$ and integrate $\prod_{j=0}^{M-1}h(z_j,z_{j+1})^\beta$ against $\prod_{j=1}^{M-1}d\mu(z_j)$. We use $\beta=3$ and vary it near 3 to measure the scalar cost. The same $o$ allows direct concatenation on faces. There are no other prescribed shapes. Write

$$
 e^{i\Theta}=\prod_j U(z_j,z_{j+1}),\quad
 T_m(z,w)=h(z,w)^\beta U(z,w)^m,\quad
 P_m(M)=T_m^M(o,o),\quad b_m=P_m/P_0 .
 \tag{2}
$$

The power is kernel composition with $d\mu$. Möbius translations preserve $h,d\mu$ and multiply $U$ by endpoint phases that cancel in a loop. We can take $o=0$. The ratio $b_m=\mathbb E\cos(m\Theta)$ is real by reflection and even in $m$. For $M=2k$ the numerator is $\int |T_m^k(o,z)|^2d\mu(z)\ge0$. Two hops give $b_m=1$ for every $m$ and no resolution. All subsequent length comparisons are over **even** lengths.

## 2 · Exact return amplitudes

Put $u=\sinh^2(d/2)$, so the radial measure about any point is $du$. A row of $|T_m|$ integrates to $2/(\beta-2)$ and its squared norm is $1/(\beta-1)$. By covariance and rotations write $T_m^M(z,w)=U(z,w)^m F_{m,M}(u)$, with $F_{m,M}(0)=P_m(M)$. The return formula at $\beta=3$ is

$$
 \begin{aligned}
 P_0(M)&=2(4/\pi)^M\int_0^\infty s\tanh(\pi s)
       \left(\frac{\pi s}{\sinh(\pi s)}\right)^M ds,\\
 P_1(M)&=2\int_0^\infty s\coth(\pi s)
       \left(\frac{\pi s}{\sinh(\pi s)}\right)^M ds,\\
 P_m(M)&=(m-1)\left(\frac{2}{m+1}\right)^M+
                \left(\frac{3-m}{m+1}\right)^M P_{m-2}(M),\quad m\ge2.
 \end{aligned} \tag{3}
$$

### The first two integrals

Move to the upper half-plane with measure $dx\,dy/(4\pi y^2)$, in the translation and dilation invariant frame of the Gaussian. From $i$ to $x+iy$ the real part of the phase is $(1+y)/\sqrt{(1+y)^2+x^2}$. In this frame $y^{1/2+is}$ is a generalized eigenfunction since $x'+iy'\mapsto x+y(x'+iy')$ preserves the kernel. The integrals against its absolute value converge by the one-step calculation below at $s=0$, then by iteration with the scalar kernel. This justifies multiplying transforms under composition.

Set $t=\log y$, $v=x/(2\sqrt y)$, $b=\sinh^2(t/2)$. Then $u=b+v^2$. For $m=0,1$ the imaginary part integrates to zero in $v$, and the eigenvalue for the $M$-step kernel is the Fourier transform $\int e^{ist} A_m(t)\,dt$, where

$$
 A_m(t)=\frac{(1+b)^{m/2}}{2\pi}\int_b^\infty
 \frac{F_{m,M}(u)}{(1+u)^{m/2}\sqrt{u-b}}\,du .
$$

In one step $F=(1+u)^{-\beta/2}$. Integrating first in $v$, then substituting $y=e^t$ and using the [beta integral](https://dlmf.nist.gov/5.12#E1) gives, with $q=(\beta-1)/2$,

$$
 \widehat A_0(s)=\frac{|\Gamma(q+is)|^2}{\Gamma(q+1/2)^2},\qquad
 \widehat A_1(s)=\frac{|\Gamma(q+is)|^2}{\Gamma(q)\Gamma(q+1)} .
 \tag{4}
$$

At $\beta=3$ the one-step densities are $1/(4\cosh^2(t/2))$ times $4/\pi$ and $1$, respectively. Their transforms are the same constants times $f(\pi s)$ with $f(y)=y/\sinh y$.

To invert, apply the right-hand Abel integral twice. The inner integral $\int_a^u[(b-a)(u-b)]^{-1/2}db$ is $\pi$. Differentiating the resulting primitive, or shifting the lower endpoint before differentiating, gives

$$
 P_m=-2\int_0^\infty
       \frac{[A_m(t)/\cosh^m(t/2)]'}{\sinh(t/2)}\,dt .
$$

The radial row bound justifies the iterated integral. The transforms decay exponentially, the densities are even at zero, and the derivative can also be obtained from the absolutely convergent inverse transform. Inserting a cosine at frequency $s$ gives for order zero the integral $s\int_0^\infty\sin(st)/\sinh(t/2)\,dt=\pi s\tanh(\pi s)$. For order one the two terms give $\pi s\tanh(\pi s/2)+\pi s/\sinh(\pi s)=\pi s\coth(\pi s)$. These identities follow by expanding $1/\sinh$ in odd exponentials and using the [partial fractions of coth](https://dlmf.nist.gov/4.36#E3), plus the logistic transform above. The inverse Fourier factor gives (3). For other $\beta$ substitute the $M$th powers from (4) in place of the respective powers of the one-step transforms in (3).

### The recurrence for every other order

Keep $\beta$ variable. Write $D_m=A_z\partial_{\bar z}+(m/2)z$. Direct differentiation gives

$$
 D_m^z T_m(z,w)=\frac{\beta-m}{2}\frac{w-z}{1-\bar z w}T_m(z,w).
$$

Integrating by parts, $T_{m-2}D_m$ has kernel
$-A_w\partial_{\bar w}T_{m-2}+(m/2-1)wT_{m-2}$, equal to
$\frac{\beta+m-2}{2}\frac{w-z}{1-z\bar w}T_{m-2}$. The fractions times their kernels agree after stripping the scalar prefactors. Consequently

$$
 D_m T_m^M=c_m^M T_{m-2}^M D_m,\qquad c_m=(\beta-m)/(\beta+m-2).
$$

One can start with compactly supported tests. In a composition insert smooth cutoffs at distance $R$ with bounded hyperbolic gradients, then send $R$ to infinity. Derivatives at the exposed end after multiplication by $A$ cost at most a constant times the scalar kernel, by the displayed derivative and $|w-z|\le |1-\bar z w|$. The row bounds and dominated convergence kill the cutoff terms. This also justifies differentiating the composed kernels.

At $w=0$ use the radial variable $l=-\log A_z$ and abbreviate $F_j=F_{j,M}(e^l-1)$. Cancel the factor $z$ and extend by continuity. The result is
$$
 F_m'+(m/2)F_m=c_m^M(F_{m-2}'-(m-2)F_{m-2}/2).
$$
Multiply by $e^{(1-m/2)l}$ and integrate from zero to infinity. The upper boundary vanishes by radial integrability and the derivative bound away from zero. On the left the extra integral is
$$
 (m-1)\int_0^\infty e^{(1-m/2)l}F_m\,dl
 =(m-1)\,T_m^M[A^{m/2}]\big(0\big)
 =(m-1)\left(\frac{2}{\beta+m-2}\right)^M .
$$
Indeed, set $w=(z+a)/(1+\bar z a)$. The phase times $A_w^{m/2}$ reduces to $A_z^{m/2}A_a^{m/2}(1+\bar z a)^{-m}$, whose last factor has angular mean one. The right side integrates to $-c_m^MP_{m-2}$. Thus

$$
 P_m=(m-1)\left(\frac{2}{\beta+m-2}\right)^M+c_m^M P_{m-2}.
 \tag{5}
$$

In particular $P_2=(2/3)^M+3^{-M}P_0$ and $P_3=2^{1-M}$ at power three. For even $M$ iterating gives the separate check
$$
 P_m=\sum_{j=m,m-2,\ldots,\ j\ge2}(j-1)
       \left(\frac{2(j-1)}{m^2-1}\right)^M
       +{\bf1}_{2\mid m}\frac{P_0}{(m^2-1)^M}.
$$
For $K\ge2$, summing over $m>K$ bounds the tail of $b_m$ by
$K^3(2/K)^M/[(M-3)P_0]+K(K^2-1)^{-M}/(2M-1)$ by integral comparison. The record suppresses a numerical remainder that underflows. Small coefficients may round to zero.

## 3 · Why one step wins and why eight hops work best

For all $m\ge2$, even $M\ge2$ and $\beta$ near three,
$$
 0\le P_m(M)\le \frac{1}{\beta-1}
       \left(\frac{2}{\beta+m-2}\right)^{M-2} .
 \tag{6}
$$
For orders zero and one use (4), bounded by its value at zero, and $P_j(2)=1/(\beta-1)$. For $m=2,3$ the required comparisons $|c_m|\widehat A_{m-2}(0)\le 2/(\beta+m-2)$ are strict at three and persist by continuity. For $m\ge4$ the induction uses $|\beta-m|\le\beta+m-4$ and
$4(m-1)(\beta-1)+(\beta-m)^2=(\beta+m-2)^2$.

Now take $\beta=3$. Normalize the order-one integral at $M=2$ into a probability measure. Jensen applied to $f^2$ and the exponent $(M-2)/2$ gives
$$
 P_1(M)\ge \tfrac12(2P_1(4))^{(M-2)/2},
 \qquad P_1(4)=5/6-\pi^2/18>2/9.
$$
Thus $P_1>P_m$ for all $m\ge2$ when $M\ge4$. Also $P_2\ge(2/3)^M>\frac12(1/2)^{M-2}\ge P_m$ for $m\ge3$. Hence the worst competitor is **exactly order two**. The score at order one is below 1 since continuously varying a triangle inside the bridge changes its phase on an open set.

| Hops | $b_1$ | $b_2$ | Separation $b_1-b_2$ |
|---:|---:|---:|---:|
| 4 | .882319452 | .623825977 | .258493475 |
| 6 | .706051424 | .290101935 | .415949489 |
| **8** | **.534454935** | **.117166494** | **.417288442** |
| 10 | .390348212 | .043606527 | .346741685 |

The difference between six and eight is small enough to warrant exact bounds. $P_0$ is log convex in $M$ by Cauchy–Schwarz, and $P_0(8)>P_0(6)$. $P_1$ decreases since $0<f(y)<1$ for $y>0$. For every even $M\ge10$, even $b_1$ alone is at most $.390349$. The four comparisons in the table therefore settle the infinite optimization.

Here is how the program encloses them with rational arithmetic. With $n=M/2$ and $\prod_{j=1}^{n-1}(1-j^2X)=\sum c_j X^j$, integration by parts in the order-one integral followed by expansion of $\sinh^{-M} y$ gives
$$
 P_1=\frac{M+1}{\pi^2}\sum_j c_j\zeta(2+2j).
$$
Indeed the coefficient of $e^{-2ky}$ in $\sinh^{-M} y$ is $2^M\binom{k+n-1}{M-1}$ for $k\ge n$. Its polynomial continuation vanishes for $1\le k<n$. For order zero take $z=e^{-2y}$ and expand $2^M z^n/[(1-z)^{M-1}(1+z)]$ by partial fractions. This gives
$$
 P_0=\left(\frac4\pi\right)^M\frac{(M+1)!}{2^{M+1}\pi^2}
 \sum_{k\ge1}\frac{\sum_{j=1}^{M-1}2^j\binom{k-n+j-1}{j-1}+2(-1)^{k-n}}{k^{M+2}}.
$$
Here too the generalized binomials cancel the alternating term at $1\le k<n$ by the binomial theorem. The polynomial has only even powers for the four cases, checked over the rationals. Use the [even zeta formula](https://dlmf.nist.gov/25.6#E2) and alternating bounds on $16\arctan(1/5)-4\arctan(1/239)=\pi$. All comparisons use the full rational brackets. The record rounds them outward to twelve decimal places.

## 4 · From alignment to the other project's mirror

Expose all dials in a trial to the same loop angle. If $X_j=e^{ij\Theta}$, form $S(i,j)=\mathbb E\,\mathrm{Re}(\overline X_i X_j)=b_{|i-j|}$. A common unknown rotation in each trial cancels. For each dial keep every **other** dial with maximal score. The resulting relation is exactly adjacency on the integer line. This uses the entire family of integer characters with a common phase convention. It does not manufacture that family or identify a missing dial from arbitrary data.

The [Clock project at f672f54](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1414) defines adjacency by a single meeting. Its [unique mirror](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1616) exchanging $i,k$ sends $j$ to the unique $l$ with
$$
                         l-k=i-j .
$$
This transports an oriented difference although the unmarked chain has neither a distinguished zero nor a global choice of direction. The [one-mark theorem](https://github.com/tomdif/the-clock-with-one-button/blob/f672f54d99beedf52b14d05debb010e8246a0609/chain/Chain.lean#L1649) gives unique addition and two compatible multiplications under that project's recursion axioms. The new Lean file imports the actual source and proves these consequences from the score profile and strict separation.

### A blind readout test

Sample $M-1$ open steps by $z\mapsto(z+a)/(1+\bar z a)$ with uniform azimuth of $a$ and uniform $\sqrt{1-|a|^2}$ on $[0,1]$. This is $h^3d\mu/2$ in the recentered disk. Accept with probability $h(z,0)^3$ at the last point. The acceptance probability is $P_0(M)/2^{M-1}$. For eight hops 4,264 of 1,638,400 proposals passed. Use the first 4,096, split into eight disjoint batches.

Randomly permute 73 consecutive dials in each batch. The estimator sees only their two real output coordinates. Join distinct dials above the prespecified midpoint threshold $.3258107144$. In all eight trials it found all 72 edges with no extras. Traversal from an endpoint recovered the sequence up to reversal. The lowest neighbor score was $.519859$ and the highest other score was $.178242$. Actual labels entered only to simulate the outputs and check the answer.

Each score is an average of 512 independent values in $[-1,1]$. Only 72 distinct positive differences occur because trials are shared. The exponential bound for each centered variable follows from the second derivative of its log moment generating function being a tilted variance at most one. Optimizing the exponential bound and taking a union over both tails gives failure probability at most
$144\exp[-512(.20864422)^2/2]<.002083$ **per batch**. This guarantee assumes exact shared characters and independent accepted paths. It does not give finite-sample uniform recovery of an infinite line.

## 5 · What escapes when we only measure the angle

### The small preference and the local cost

Near $s=0$, $\log f(\pi s)=-\sigma^2s^2/2+O(s^4)$ with $\sigma^2=\pi^2/3$. The only maximum is at zero and the tails are exponential. In (3) the two measures at the origin are asymptotic to $2\pi s^2ds$ and $(2/\pi)ds$. Scaling $s$ by $M^{-1/2}$ yields
$$
 P_0\asymp (4/\pi)^M M^{-3/2},\qquad
 \delta_M=b_1\sim\frac M3\left(\frac{\pi}{4}\right)^M.
 \tag{7}
$$
In fact the ratio of the two leading Gaussian integrals contributes $M\sigma^2/\pi^2$. From (6), $\sum_{m\ge2} b_m=O(M^{3/2}(\pi/6)^M)=O(\delta_M^{9/4})$. The series comparison is uniform since $\sum_{m\ge2}(3/(m+1))^{M-2}$ is bounded for $M\ge4$. Thus the density relative to uniform angle measure is $1+2\delta_M\cos\theta+O(\delta_M^{9/4})$ uniformly.

For $C_M=-\sum_j\log h_j$ the moment generating function is $P_0(M,3-t)/P_0(M,3)$ with the second argument now recording the power. Write $\Lambda(\beta)=\Gamma(q)^2/\Gamma(q+1/2)^2$. Equation (4) gives $\log P_0=M\log\Lambda-\frac32\log M+O(1)$. The remainder has bounded first and second power derivatives near three. To see this, divide the transform by $\Lambda$ before rescaling. Its log and its first two power derivatives vanish to second order in $s$ there, giving a polynomial times a Gaussian majorant near zero. Away from zero the modulus is strictly smaller than one by the continuous positive one-step density, with exponential tails uniform on a compact power interval. The differentiated tails are integrable by the same bound with polynomial factors.

Logarithmic differentiation, or the half-integer gamma identities, gives
$$
 \lim\frac{\mathbb E C_M}{M}=2-2\log 2=.613706\ldots,\qquad
 \lim\frac{\operatorname{Var}(C_M)}M=2-\pi^2/6=.355066\ldots .
 \tag{8}
$$
The corresponding mean on an open walk is 1. The bare scalar action is $3C_M$. Since $\log\Lambda(3-t)$ is differentiable at zero in $t$, exponential tilts bound either fixed deviation of $C_M/M$ from its limit by $O(e^{-cM})$. The same concentration holds uniformly at each angle. Indeed at nearby powers (4) has a strictly smaller peak at order one than at zero, and (6) controls the rest. The angle densities are uniformly $1+O(e^{-c'M})$, so fixing an angle multiplies the tilt ratio by $1+O(e^{-c'M})$. Positive reweighting that sees only the angle preserves the bound whenever it can be normalized.

### Conditioning on a total angle

Let $M=2k$ and call the midpoint $Z=z_k$. Its unnormalized joint Fourier coefficients with the total angle are the **nonnegative functions** $|T_m^k(o,z)|^2$, by splitting the path into two halves. Their integrals are $P_m(M)$. Consequently if $S_M=\sum_{m\ge1}b_m<1/2$,
$$
 \sup_\theta\left\|\mathcal L(Z\mid\Theta=\theta)-\mathcal L(Z)\right\|_{\rm TV}
 \le\frac{2 S_M}{1-2 S_M}.
 \tag{9}
$$
The series converges absolutely in $L^1(d\mu)$, which specifies the continuous version of the conditional law. Before renormalization the nonconstant terms cost at most $2S_M$ in that norm. Normalizing adds at most $2S_M$ in the numerator and the denominator is at least $1-2S_M$. Total variation uses half the norm. Any positive weighting of angles, even a sharply concentrated face weight depending on several links, is a mixture of these conditional distributions for a given link. It obeys the same bound.

For $M=32$, direct integration through harmonic eight estimated TV distances $.00248$ at zero and $.00253$ at $\pi$, against the full bound $.01045$ rounded up. This is a diagnostic of the conditional law. The inequality covers the omitted harmonics.

### How far the midpoint moves

Let $r=d(o,Z)$ in curvature units. For **every** fixed angle and also without conditioning,
$$
 \frac r{\sqrt M}\Longrightarrow |G|,\quad
 G\sim N\!\left(0,\frac{\pi^2}{12}I_3\right),\qquad
 \frac{\sqrt{\mathbb E r^2}}{\sqrt M}\longrightarrow\frac{\pi}{2}.
 \tag{10}
$$
The three coordinates describe the limiting radial density. They do not identify the number of spatial dimensions. For context, [Chen and Miermont](https://arxiv.org/abs/1609.01907) discuss the radial excursion limit for continuous hyperbolic Brownian bridges. The finite Gaussian-overlap steps here require their own calculation.

Let $q_k$ be the density of the sum of $k$ independent standard logistic variables. Inverting the Abel integral at $\sinh^2(r/2)$ gives
$$
 \frac{F_{0,k}(\sinh^2(r/2))}{(4/\pi)^k}
 =-2\int_r^\infty\frac{q_k'(t)\,dt}
 {\sqrt{\sinh^2(t/2)-\sinh^2(r/2)}} .
$$
For $s>0$, fixed $u\ge0$, $k q_k'(s\sqrt k+u)\to\phi_\sigma'(s)$ where $\phi_\sigma$ is the centered Gaussian density of variance $\sigma^2$. Moreover $|k q_k'(t)|\le C(1+|t|/\sqrt k)^{-3}$. For details, the transform of the scaled density is $f(\pi\xi/\sqrt k)^k$. It is bounded by $\exp[-c\min(\xi^2,\sqrt{k}|\xi|)]$ from the expansion at zero and exponential decay away from zero. The first three derivatives of its log are bounded respectively by $C|\xi|,C,C$ using the removable singularities at zero and the explicit $\log f$. The transform times $\xi$ and its first three derivatives therefore have uniformly bounded $L^1$ norms. Fourier inversion and three integrations by parts give the assertions.

At $r=s\sqrt k$ multiply the Abel integral by $k e^{r/2}$ and put $t=r+u$. For $r\ge1$ the scaled inverse denominator is bounded by $C/\sqrt{e^u-1}$ and tends to $2/\sqrt{e^u-1}$. Its basic integral $\int_0^\infty du/\sqrt{e^u-1}=\pi$. Thus the scaled radial kernel tends to $-4\pi\phi_\sigma'(s)$ and is bounded by $C(1+s)^{-3}$. For $r<1$ the Cauchy–Schwarz bound splitting $k$ as evenly as possible gives $F_{0,k}\le C(4/\pi)^k k^{-3/2}$, also proving that every fixed compact set has midpoint probability $O(M^{-3/2})$.

The radial density is $F_{0,k}^2\sinh(r)/(2P_0(2k))$. The limiting density in $s$ is proportional to $s^2e^{-s^2/\sigma^2}$. The bound just proved permits convergence through the fourth moment. Dividing $s$ by $\sqrt2$ gives (10) unconditionally. For conditional second moments apply Cauchy–Schwarz to each midpoint coefficient with weight $r^2/M$. Since $|T_m^k|\le T_0^k$, the result divided by $P_0$ is at most $C\sqrt{b_m}$. The sum over positive $m$ tends to zero by (6) and (7). This extends the RMS statement uniformly in angle, beyond the distributional comparison (9).

| $M$ | Mean $C_M/M$ | RMS distance divided by $\sqrt M$ |
|---:|---:|---:|
| 8 | .499232 | 1.26306 |
| 32 | .581487 | 1.38375 |
| 128 | .605288 | 1.46688 |
| 512 | .611574 | 1.51638 |
| Limit | .613706 | 1.57080 |

A rotation-only measurement can therefore be insensitive to large local deformations. This is the second connection to the pair test in the film. The distance used here is hyperbolic shape distance. It cannot be converted into the film's $3.32^\circ$ error by changing units.

## 6 · A bounded version and a test between contacts

Restrict all shapes to $|z|\le R$ about $o=0$, with $0<R\le1/\sqrt2$. This is an additional physical restriction. Now $r\le2\operatorname{arctanh}R$. We prove
$$
 b_1^{(R)}\sim C_R\rho_R^M,\qquad .94\le\rho_R<1,\qquad
 \sum_{m\ge2} b_m^{(R)}=O((b_1^{(R)})^{9/4}) .
 \tag{11}
$$
Here $C_R>0$ depends on the endpoints and the exponent is a sufficient bound. The order-one score is strictly largest among distinct dials at every even $M\ge4$. The eight-hop optimum was proved for the unrestricted case only.

### Compare all angular orders on one pair of radii

Use the radial operators $K_m$ obtained by azimuthal averaging of (1) and (2) on the disk. A path that begins and ends at zero uses just these operators, by rotational invariance. Write $p=|z||w|\le1/2$, $A=\arcsin p\le\pi/6$. Suppress the common positive factor $H=(A_zA_w)^{3/2}$. The angular averages are
$$
 K_m/H={}_2F_1((3+m)/2,(3-m)/2\,;\,1\,;\,p^2),\qquad
 K_1/H=(1-p^2)^{-2}.
$$
This follows by taking the constant coefficient of the two binomial expansions. Euler's transformation gives
$K_0/K_1={}_2F_1(-1/2,-1/2\,;\,1\,;\,p^2)\le 1+49/768$.
Indeed the linear coefficient is $1/4$ and all subsequent coefficients are at most $1/64$. Hence $K_1\ge.94 K_0$ and $H\le K_0\le1.9H$ pointwise.

Put $D=K_0-K_1$ and $B=K_0-3D$. We claim $|K_m|\le B$ pointwise for every $m\ge2$. Under the angular measure weighted by $|1-pe^{i\varphi}|^{-3}$ the phase $\alpha=-\arg(1-pe^{i\varphi})$ has support $[-A,A]$. For $p>0$ its density is proportional to
$$
 \frac{1+p^2-2\sin^2\alpha}{\sqrt{p^2-\sin^2\alpha}} .
$$
To see this, the two lengths on the ray are $l_\pm=\cos\alpha\pm\sqrt{p^2-\sin^2\alpha}$, the Jacobians are $l_\pm/\sqrt{p^2-\sin^2\alpha}$ and $l_+l_-=1-p^2$. The cosine mean of order $m$ is $K_m/K_0$.

* If $(m+2)A\le\pi$, $|\cos(m\alpha)|\le\cos(2\alpha)\le 1-3(1-\cos\alpha)$ throughout the interval. Average this inequality.
* Otherwise $mA>\pi-2A\ge2\pi/3$. The density contains a uniform component of mass at least $2(1-p^2)^{3/2}/[\pi(1+p^2)]>.32$. For this bound, the unnormalized density is at least $(1-p^2)/p$, its integral is at most $\pi(1+p^2)/\sqrt{1-p^2}$ by the substitution $\sin\alpha=p\sin t$, and $A\ge p$. The absolute uniform cosine average is $|\sin(mA)/(mA)|<.43$ by monotonicity on $[2\pi/3,\pi]$ and the bound $1/\pi$ thereafter. Thus $|K_m|/K_0\le1-.32(1-.43)<.82\le B/K_0$.

At $p=0$ equality holds. Everywhere else $0<B<K_1$. Since the first and last steps have identical positive radial functions $v(z)=A_z^{3/2}$, the return $\langle v,K_m^{M-2}v\rangle$ is strictly smaller than the order-one return for $M\ge4$.

### Why the same correction survives confinement

Normalize all radial operators by the top eigenvalue $\lambda_0$ of $K_0$. In the following comparison use the same letters for these scaled kernels. They are compact self-adjoint. The strictly positive kernels $K_0,K_1,B$ have simple top eigenvalues equal to their norms and a strict modulus gap. For example, taking the absolute value in a maximizing Rayleigh quotient rules out sign changes and an eigenvalue at the negative extreme. Orthogonality then gives simplicity. Write $\rho_R=\|K_1\|$. Positivity gives $.94\le\rho_R<1$, and the positive overlap with $v$ gives the first asymptotic in (11).

The second eigenvalue of $K_0$ is at most $.45$. Indeed $H$ is rank one with norm at most one and $|K_0-1.45H|\le.45H$. A pointwise absolute kernel bound by a positive kernel bounds the operator norm by testing against absolute values. Also $0\le D$ in quadratic form and $\|D\|\le.06$. For positivity expand $D/H=(1-p^2)^{-2}(K_0/K_1-1)$ in nonnegative powers of $p^2$ with nonnegative coefficients. Each term gives a positive rank-one kernel.

Let $u,v_B$ be positive unit top vectors of $K_0,B$ and put $b^2=1-\langle u,v_B\rangle^2$, $a^2=\langle v_B,Dv_B\rangle$, $d_0=\langle u,Du\rangle$. Projection of $u$ along $v_B$ gives $\sqrt{d_0}\le a+\sqrt{.06}\,b$. Rayleigh comparison in the other direction gives
$$
 \rho_R\ge1-d_0,\qquad
 \|B\|\le1-.55 b^2-3a^2
 \le1-\tfrac94d_0\le1-\tfrac94(1-\rho_R)\le\rho_R^{9/4}.
$$
The middle inequality is the square completion $3a^2+.55b^2\ge(9/4)(a+\sqrt{.06}\,b)^2$. The last follows by convexity.

For summability use the phase density above. After setting $\alpha=A x$, the normalized density is $g_p(x)/\sqrt{1-x^2}$ on $[-1,1]$ with $g_p$ and its first derivative uniformly bounded. Indeed $(\sin^2 A-\sin^2(Ax))/(A^2(1-x^2))$ is the product of the two sinc functions at $A(1\pm x)$, bounded away from zero with bounded derivatives. Splitting off endpoint intervals of width $1/(mA)$ and integrating by parts in the rest gives $O(\min(1,(mp)^{-1/2}))$. The trivial bound handles $mA\le1$. The square of $p^{-1/2}$ is integrable in the two radial measures on this compact disk. Hence $\|K_m\|\le C_R' m^{-1/2}$ by the Hilbert–Schmidt bound. Sum four powers of the norms and use $\|K_m\|\le\|B\|\le\rho_R^{9/4}$ on all remaining powers. The scaled order-zero return stays bounded below at large $M$. This proves (11).

| Radius cap $R$ | Maximum distance | Computed $\rho_R$ | First coefficient at 256 hops |
|---:|---:|---:|---:|
| .45 | .9694 | .99755423 | .536896 |
| .60 | 1.3863 | .99232504 | .141341 |
| .69 | 1.6959 | .98639586 | .030872 |
| $1/\sqrt2$ | 1.7627 | .98492001 | .021112 |

These are radial quadrature estimates using 28 and 48 nodes. The largest change in the reported norms or coefficients was below $2\,10^{-13}$. The results distinguish a hard bound on each shape from a constraint on a loop angle. With the unrestricted time step at the **same** $M$, the ratio of magnetic coefficients grows as $(b_1^{(R)}/\delta_M)^4\to\infty$. The cap needs recalibration.

### A direct way to tell the interactions apart

Take $R=.69$. On every hop $p\le.4761$, so $4p^2-1<-1/20$. The smooth plateau contact in [the previous study, §4](FORCE_CONTACT.md) is **identically one** here. It predicts zero loop angle and all scores equal to one. The balanced exchange has $b_1\simeq.428275$ at 64 hops under the same scalar law. This test holds the shape distribution fixed. No long-time extrapolation or choice of flux energy is required.

There is even a deterministic four-hop check. Take $0\to r\to ir\to-r\to0$, $r=.69$. Both inner phases are $-\arctan(r^2)$ in (1), and the two endpoint phases are zero. The balanced loop angle is $-2\arctan(.4761)$, approximately $-50.92^\circ$. Every plateau contact still reads one. Reversing the loop flips the balanced angle. This comparison tests the assumed microscopic rule directly.

## 7 · Return to UnifiedTheory's physical square

Fix a finite simple bipartite spatial graph with all simple four-cycles counted as squares, and spacing $a$. Use independent normalized bridges on each spacetime link before face weighting. At each temporal face concatenate four oriented paths with reversals as needed. Give each temporal face its own balanced oscillator ring. As in [the collective calculation, §§3–4](COLLECTIVE_SHAPE_MOTION.md), no oscillator ring is placed on a purely spatial face. Put
$$
 \delta=b_1,\quad x=\tau/a=2g^2\delta^4,\quad L=4M,\qquad
 \alpha=-\log(1-g\sqrt x),\quad J=[2\cosh(\alpha/L)]^{-1}.
 \tag{12}
$$
This specifies the time step and tuning at each resolution. The normalized temporal ring coefficient is
$\mu_n=e^{-|n|\alpha}(1+|n|\tanh\alpha)+O(Le^{-L})$, by the [ring determinant estimate](SHAPE_OSCILLATOR_EXCHANGE.md). The error is $o(\delta^8)$ in both regimes by (7) and (11). At fixed flux $-\log\mu_n/x\to g^2 n^2/2$.

Here is the precise substitution into the previous argument. In the flux basis the temporal diagonal is $K(n)=\prod_e\mu_{n_e}\prod_v b_{(\partial n)_v}$. The spatial convolution $D_s$ has entries $\prod_e b_{n'_e-n_e}$. Work with $K^{1/2}D_sK^{1/2}$. Outside zero divergence at least two vertices have nonzero divergence, giving $\|KQ\|\le\delta^2$. Also $\|D_s-I\|=O(\delta)$. Eliminating this complement near eigenvalue one gives the same expansion through three spatial layers as in the previous calculation. A conserved nonempty current must contain a cycle. A unit square contributes $\delta^4$ per orientation and vertical squares add only a common constant at that order.

One estimate in that proof needs strengthening for the new tail. A higher harmonic has total absolute weight $O(\delta^{9/4})$. If its connected support has just four edges, conservation on the simple four-cycle forces **the same magnitude on all four**. Such a term costs $O(\delta^9)$. If its support has at least five edges it costs at most $O(\delta^{9/4+4})=o(\delta^6)$. These are absolute sum bounds on the fixed strip. Thus the same unit four-cycles and six-cycles exhaust the terms through order six. The norm, high-flux and spectral isolation estimates in the earlier proof use only these bounds and the temporal coefficients, so they carry over.

After removing the common constant, the continuous-time generator on divergence-free fluxes is
$$
 aH=\frac{g^2}{2}\sum_e n_e^2+
     \frac{1}{g^2}\sum_{p\in P_4}(1-\cos\Theta_p).
$$
The magnetic normalization comes from $2\delta^4/x$. A different multiplier of $x$ changes it. This is a fixed-graph limit and still requires a calibration. In particular the result does not derive a spatial continuum or a value of $g$.

On the four-edge square the target matrix in physical flux has diagonal $2g^2n^2+1/g^2$ and off-diagonals $-1/(2g^2)$. At $g=.83$ its computed first gap is $1.819842007$ in units of $1/a$. The independently computed coefficient from [the six-edge operator, equation (11)](COLLECTIVE_SHAPE_MOTION.md) is $8.925273439$. Thus the finite-step prediction is $\mathrm{gap}=\mathrm{gap}_0+8.925273439\,\delta^2+o(\delta^2)$ for this coupling.

| Shape law | Hops | Raw gap | After subtracting predicted shift | Change from flux cutoff 4 to 6 |
|---|---:|---:|---:|---:|
| Free | 16 | 1.98602829 | 1.82561877 | $1.26\,10^{-6}$ |
| Free | 24 | 1.82663259 | 1.81985437 | $3.69\,10^{-7}$ |
| Free | 30 | 1.82039885 | 1.81984197 | $6.62\,10^{-7}$ |
| Bounded, $R=.69$ | 256 | 1.82836767 | 1.81986132 | $3.83\,10^{-7}$ |
| Bounded, $R=.69$ | 352 | 1.82045514 | 1.81984197 | $3.41\,10^{-7}$ |
| Matched to old $N=9$ | 28 or 30 | 1.82054769 | 1.81984193 | $7.22\,10^{-7}$ |

The last row preserves the earlier clock exactly at the level of the first harmonic. With $y=(10/13)^{2N}$, bracket $y$ by $\delta_M,\delta_{M+2}$ on the decreasing branch. Mix **normalized** bridges with short probability $(y-\delta_{M+2})/(\delta_M-\delta_{M+2})$. Two idle endpoint steps on the short path keep $L$ common while leaving its phase unchanged. At $N=9$ the short probability is $.24033336$. The higher-mode estimate persists since successive ratios tend to $(\pi/4)^2>0$. This optional mixture makes a direct finite-resolution comparison possible. The free and bounded calculations need no such mixture.

The transfer calculation retained all four fluxes independently, including all divergences in each box, up to $13^4=28,561$ states. It used the normalized determinant approximation, checked against all thermal modes on angle grids for the shorter rings. Corrected residuals near $4\,10^{-8}$ at the longest lengths are smaller than the observed change of cutoff. The cutoff comparison measures sensitivity. It gives no certified error enclosure.

## 8 · Verification and remaining physical question

The [program](scripts/free_shape_bridge.py) independently applied the radial angular averages to 90 combinations of length and harmonic, with maximum relative discrepancy $8.24\,10^{-9}$ against (3). It also checked the exponential tilt by varying the overlap power directly, sampled closed paths by rejection, and computed 16 four-flux transfers. The [record](data/free_shape_bridge.json) includes both flux cutoffs, the compact spectra, the score trials and the 120 radius and orientation combinations of the four-hop test. That test calls the [two-setting force implementation](scripts/force_contact.py) on the log determinant and the [original Gaussian calculation](scripts/shape_clock_connection.py) on real frames. The sharp radial event probabilities in the record use quadrature bin indicators and are only rough estimates.

**Formal scope.** The 43 declarations are split between two Lean projects.

* [Return](UnifiedTheory/Audit/BridgeReturn.lean) checks 10 algebraic steps behind the radial reduction.
* [Gap](UnifiedTheory/Audit/BridgeGap.lean) checks 7 results including the all-order induction conditional on the recurrence and base bounds.
* [Conditioning](UnifiedTheory/Audit/BridgeCondition.lean) checks 10 bounds and identities for normalization, mixing and calibration.
* [Cap](UnifiedTheory/Audit/BridgeCap.lean) checks 7 scalar comparisons in the compact spectral estimate and the order-zero plateau test.
* [Buttons](experiments/clock_flux/BridgeButtons.lean) checks 9 consequences against the pinned upstream chain. The [runner](experiments/clock_flux/check_buttons.sh) verifies the source digest, rebuilds it separately and then checks the import.

The Abel transform, differentiation under the integral, moment limits, compact operator estimates and physical transfer argument are written proofs. The rational comparison is a Python certificate. The sampling and spectral calculations are numerical tests. No assertion about the physical world follows solely from the software checks.

**Next discriminating measurement.** Hold the four shapes in §6 fixed, compare both orientations, and measure the returning oscillator frame before any averaging. A phase that reverses with the loop separates the balanced coupling from the force plateau on that disk. A second probe of the midpoint distinguishes bounded from unrestricted ensembles even when their square gaps are matched. The outstanding dynamical problem is whether a local Hamiltonian with genuinely mobile shapes can realize one of these measures during the trace while preserving the absolute electric energy.
