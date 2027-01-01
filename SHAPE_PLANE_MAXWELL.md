# Can the clock that measures shape produce a Maxwell field?

18 December 2026 · UnifiedTheory · [Numerical and symbolic tests](scripts/shape_plane_maxwell.py) · [Run data](data/shape_plane_maxwell.json) · [Previous shape result](SHAPE_CLOCK_CONNECTION.md) · [Film analysis](CLOCK_FILM_UNIFIEDTHEORY.md)

**The sharpest test is the cost of doubling electric flux.** On one link compare the energies of integer Fourier modes 2 and 1 above mode 0. They cost four to one for Maxwell's quadratic kinetic term. In a specified extension of our oscillator model I get four to one for three ordinary clocks, also four to one for two ordinary clocks and one doubled clock, and **two to five** for one ordinary clock and two doubled clocks. The ordinary phase distinguishes a half-turn, the doubled phase loses it. The lost branch can survive the continuum-time limit as a penalty for odd flux. Measuring the small-angle stiffness alone would miss it.

This is a constructive, conditional result. The original carrier has an ordinary phase and a doubled readout. To turn either into a field theory I supply a spatial lattice, internal shape paths per link, a rule for preserving oscillator energy levels around each square, independent traces and a time scaling. The direct extension using two freely propagating shape pairs fails an exact test below. No part of this calculation fixes the electromagnetic coupling, establishes that nature uses the extended model, or resolves a four-dimensional topology question.

## 1 · Let two smooth shape planes try first

Use radians and the signature $(-,+,+,+)$. In one copy of the [two-shear carrier](TWO_FIBER_VACUUM_SHEAR.md), the coordinates are $u$ and $v>0$. The old marker result in a triangular frame gives

$$
 A=-\frac{du}{2v}=p\,dq,\quad F=dA=dp\wedge dq,\quad
 p=-1/(2v),\quad q=u .
$$

A single plane forces $F\wedge F=0$. Allow two independent pairs to depend on all four coordinates and read the **product** of their unit phases. This is a choice of representation. The original metric reduction had only two base coordinates, so these extra dependences are a real extension. The curvature becomes $F=dp_1\wedge dq_1+dp_2\wedge dq_2$. Put $E_i=F_{ti}$ and $B=(F_{yz},F_{zx},F_{xy})$. Then

$$
 F\wedge F/2=dp_1\wedge dq_1\wedge dp_2\wedge dq_2
 = (\mathbf E\cdot\mathbf B)\,dt\wedge dx\wedge dy\wedge dz .
$$

Every set of six components is possible at a point. For $(E,B)=((a,b,c),(d,e,f))$ with $a\ne0$, take the four covectors $(1,0,-f/a,e/a),(0,a,b,c),(0,0,1,0),(0,0,0,(ad+be+cf)/a)$ in order. Permute axes to find another nonzero pivot or use zero gradients for zero. On any constant-rank patch the local normal form for a closed two-form supplies the pairs, with unused pairs constant. Shift each $p$ negatively on a small patch. This is the [presymplectic Darboux theorem](https://arxiv.org/abs/2306.08556). Rank-changing sets and global flux require separate arguments. Globally single-valued pairs give an exact field and zero integral through each closed oriented surface.

**The ordinary shape kinetic energy fails.** Test the natural product of two hyperbolic wave maps on a flat base. For each pair use the target metric $(du^2+dv^2)/v^2$. Its equations are

$$
 \Box u-2\,du\cdot dv/v=0,\qquad
 \Box v+(du\cdot du-dv\cdot dv)/v=0.
$$

An exact solution on $y>0$ is $(u_1,v_1)=(x,\cosh t)$ and $(u_2,v_2)=(z,y)$. Differentiation gives

$$
 E_x=\frac{\sinh t}{2\cosh^2 t},\quad B_x=\frac1{2y^2},\quad
 R^x=\frac{\cosh^2 t-2}{2\cosh^3 t},\quad R^z=-\frac1{y^3},\qquad
 R^\mu=\partial_\nu F^{\nu\mu}.
$$

At $t=\log 2,y=1$, the two fields are $6/25$ and $1/2$, with dot product $3/25$. The source-free Maxwell residual has entries $-14/125$ and $-1$. Direct oscillator transport around small spacetime squares, followed by centered differencing at spacing 0.0025, gave $-0.1120012$ and $-1.0000125$. Thus the field passes the old algebra test while failing the equation of motion. A current defined afterwards as the residual would explain nothing about the origin of charge.

### Why simply writing down the Maxwell action leaves a problem

If we *supply* the usual curvature action with conserved external current $j$, its residual $R^\mu=\partial_\nu F^{\nu\mu}-j^\mu$ need only annihilate $dq_a$ and $dp_a$. This follows by integrating $\delta A=\sum_a(\delta p_a\,dq_a-\delta q_a\,dp_a)$ modulo an exact term against $R$. Full rank forces $R=0$. On a degenerate patch take $p=x^2-2$, $q=t+z$, $|x|<1$, the other pair constant and $j=0$. Here $R=(-2,0,0,2)$ satisfies both projected equations. This is a null field with a nonzero current. See the related [composite field construction](https://arxiv.org/abs/hep-th/9505128) and [Euler potentials in force-free electrodynamics](https://arxiv.org/abs/1401.6159).

At a smooth background where $F=0$, the differential of the map into $r$ canonical pairs has isotropic image and rank at most $r$. For two pairs all the three-row minors vanish, as checked directly in Lean. The linearized potential, modulo a gradient, lies in the span $S$ of those background gradients. For a generic null wave covector $k$ with $k\cdot S\ne0$, the condition $k\cdot\delta A=0$ removes one more dimension. Thus at most one ordinary transverse polarization remains for such directions. If $S=0$ there are none. This is a local, regular linearization test. It allows singular parameterizations and different backgrounds elsewhere.

Three pairs with $q_i=x^i$ and constant $p_i$ span temporal gauge and allow both polarizations. Their projected equations still need Gauss's law in the initial data. Four independent $q_\mu=x^\mu$ with $p_\mu=A_\mu-C_\mu<0$ on a small patch reproduce an arbitrary local potential up to a gradient and give full variational rank, even at zero curvature. That construction already assumes the desired action.

## 2 · Replace a point value by a path inside each link

Now change the model. Put a private sequence of shape excursions on each oriented edge of a Euclidean lattice with three spatial directions and one time direction. The reversed edge uses the inverse rotation. Endpoints have the same reference shape but may carry different frames. **One internal shape plane suffices here.** Independent paths on different edges remove the smooth-pullback rank restriction. They are extra degrees of freedom.

The previous oscillator calculation gives a real ground overlap $h>0$ and the first excited matrix $D=h^2 R(U)$, with $R$ the real planar rotation. A projected swap of a resident excitation contributes $h^3 U$ in the positive circular state. Use $u+iv=i(1+z)/(1-z)$, $|z|<1$. From $w$ to $z$,

$$
 h^2=\frac{(1-|z|^2)(1-|w|^2)}{|1-\bar z w|^2},\qquad
 U=\frac{|1-\bar z w|}{1-\bar z w}
 \quad\text{up to endpoint phases}.
$$

The endpoint factors cancel around a closed path. On a geodesic this angle in the fixed endpoint frames equals the integrated infinitesimal connection. One can send the geodesic to a diameter by a disk isometry, where both rotations vanish in a radial frame. Equivalently the factors from a disk Möbius transformation telescope.

### A sampling law made from the existing overlap

Pin a triangle $0\to z\to w\to0$, using the original positive factor $h^b$ on each edge, $b\ge3$, and invariant area at the two free vertices. With $x=|z|^2$, $y=|w|^2$ and relative angle $\alpha$, its density relative to $dx\,dy\,d\alpha$ is proportional to

$$
 \frac{(1-x)^{b-2}(1-y)^{b-2}}{|C|^b},\qquad
 C=1-\sqrt{xy}e^{i\alpha},\qquad U_\triangle=|C|/C .
$$

The old pinned-tree bound makes this integrable. Independent pinned repetitions are a new choice of graph. Their phases converge to uniform circle measure, often called Haar measure, **before** adding interactions. Here is a useful proof of uniform convergence.

Rotate $z$ to radius $s$ and change the other vertex to $C=\ell e^{i\theta}$. Drop its factor $(1-|w|^2)^{b-2}\le1$. The angular density is bounded by a constant times

$$
 \int_0^1 \frac{(1-s^2)^{b-2}}{s}
 \int_{1-s}^{1+s}\ell^{1-b}\,d\ell\,ds .
$$

Near zero the inner integral is $O(s)$. At one the power $(1-s)^{2-b}$ cancels. The density is bounded and has support containing an interval. Hence its nonconstant Fourier coefficients obey $\rho=\sup_{n\ne0}|c_n|<1$ by strictness and decay. Parseval gives $\sum_{n\ne0}|c_n|^2<\infty$. For $L\ge2$ repetitions the sup error from density 1 relative to Haar is at most $\rho^{L-2}\sum_{n\ne0}|c_n|^2$. For $b=3$ the observed first coefficient is about 0.95491. Even 64 repetitions leave about 0.0522 in that mode. This is a slow approach.

To check the density expand both powers of $C$ and integrate $\alpha$. Apart from a common constant, the coefficient at $n$ is $\sum_{j\ge0}((b+n)/2)_j((b-n)/2)_j/(b)_j^2$ using rising factorials. The script compares a truncated series, independent angular and radial quadrature, and the original real marker overlaps. It uses no fitted link phase.

On a finite graph with $M$ links, a single-link relative error at most $\epsilon<1$ bounds the likelihood ratio of *normalized* interacting measures between $[(1-\epsilon)/(1+\epsilon)]^M$ and its reciprocal, for the same positive interaction. Thus taking the link limit first suffices. In a simultaneous limit one needs control such as $M\epsilon\to0$. A finite product of excursions generally breaks the independent vertex symmetry. Uniformity is a statement about the integration measure, independent of whether the resulting fields have small curvature.

### A faster control with all side costs fixed

One can hold every overlap fixed and vary the enclosed area. Use $k=\rho_0^2=1/\sqrt2$ and the quadrilateral

$$
 0\to B=\rho_0 e^{i\phi}\to D=2\rho_0\cos\phi/(1+k)\to\bar B\to0 .
$$

Each edge has $h^2=1-k$. The two nonradial denominators equal $(1-k e^{2i\phi})/(1+k)$, giving $W=(1-k e^{-2i\phi})/(1-k e^{2i\phi})$. One such loop covers angles $[-\pi/2,\pi/2]$. Two suffice to reach any angle. The 1,024-angle real overlap test agreed within $3.0\times10^{-15}$ in complex phase. This separates equal endpoint cost from equal holonomy, the point of the film's rigid-motion test.

For this control alone choose $\phi$ uniformly in $[0,\pi)$. Write $\beta=\arg(W)/2$. The two roots of $\sin(2\phi+\beta)=\sin\beta/k$ have inverse Jacobians whose absolute values sum to $2\cos\beta/\sqrt{k^2-\sin^2\beta}$ in the variable $2\phi$. Thus $\sin\beta$ has the arcsine law on $[-k,k]$, and $\cos(2\beta)$ has the law of $\cos^2 t$ for uniform $t$. Integrating the cosine series for $|s|<1$ gives

$$
 \sum_{n\ge0}c_n s^n=\tfrac12\left(1+\frac{1+s}{\sqrt{1+s^2}}\right).
$$

Therefore $c_1=1/2$ and $c_{2j}=c_{2j+1}=(-1)^j{2j\choose j}/(2\cdot4^j)$ for $j\ge1$. The squared central binomial ratio is at most $1/(j+1)$ by induction. The sup error for $2N$ independent copies is bounded by $2\sum_{n\ge1}|c_n|^{2N}\le6\cdot4^{-N}$ for $N\ge2$, using $\sum_{j=1}^\infty (j+1)^{-N}\le1$. At $N=8$ the bound is $9.16\times10^{-5}$.

**Cost of a projected swap.** Subdivide each side of length $R=2\operatorname{atanh}\rho_0$ into $m$ equal geodesic pieces. The phase is unchanged. The magnitude over $2N$ loops is

$$
 A_{N,m}=\operatorname{sech}^{24Nm}(R/(2m)),\qquad
 0\le-\log A_{N,m}\le 3NR^2/m .
$$

This follows from $\log\cosh x\le x^2/2$. For $N=8$, the amplitude rises from $6.37\times10^{-52}$ at $m=1$ to 0.1056 at 64 and 0.96548 at 4,096. Survival probability is the square. This is a first-excitation control. It supplies no bound uniform in the entire oscillator spectrum. Keep the original sampling weights on the coarse paths and use subdivisions for probe transport only. Subdividing the sampled geometry action would change its law.

## 3 · What the oscillator has to do

At each shape use the [previous isotropic oscillator in whitened coordinates](SHAPE_CLOCK_CONNECTION.md). A rotation on its two real linear modes is a pair of complex eigenphases $e^{\pm i\theta}$. **These two signs together form one oscillator copy.** Counting them as two independent thermal traces changes the prediction.

Preserve each total occupation level $l$ during transport. One implementation is a limit of products of neighboring overlaps projected to the same level at every step. For a moving frame $E$, $\det E=1$, the infinitesimal change of variables is generated by $(\dot E E^{-1}x)\cdot\nabla_x$ in whitened coordinates, up to the active/passive sign. Its symmetric traceless part has only terms shifting total occupation by two. To see this, insert $x=(a+a^\dagger)/\sqrt2$ and $\nabla=(a-a^\dagger)/\sqrt2$ and cancel the number-preserving terms using symmetry and zero trace. Its antisymmetric part rotates the creation operators exactly as it rotates the first doublet. Projection therefore gives the $l$th symmetric power of the first rotation with the sign convention fixed by $D$.

For a fixed level and a fixed piecewise smooth geodesic path, the overlap equals identity plus this generator times the step, with quadratic remainder on each smooth piece. The ordered products converge by the finite-dimensional product estimate. Around a face of the spacetime lattice the total rotation is the oriented product of its four link phases. If its angle is $\theta$, the trace on level $l$ is

$$
 \chi_l(\theta)=\sum_{j=0}^l e^{i(l-2j)\theta}
 =\sin((l+1)\theta)/\sin\theta
$$

with continuous values at multiples of $\pi$. This is the film's integer winding rule made observable across a whole tower. The Gaussian generating function used in the script is $h\exp[Z^T(2M(M^TM)^{-1}M^T-I)Z/2]$ with $M$ the vertical stack of the two frames. Its normalized Taylor coefficients give the real Hermite overlaps. For a triangle with angle 0.348115 radians the largest absolute trace errors over levels 0 through 4 were 0.28578, 0.07429 and 0.01876 at 64, 256 and 1,024 subdivisions per side.

### Three controls that kill the proposed effect

* **Only the ground state travels.** The normalized phase factor is 1, so every nonzero Fourier coefficient vanishes.
* **Every intermediate level is allowed, without any propagation between changes of basis.** Completeness telescopes the product to the identity on a closed path. The test with a different triangle left a false angle 0.05744 at cutoff 1. Increasing the cutoff to 11 reduced it to $1.1\times10^{-8}$ radians. Some physical level separation, filtering or comparable dynamics is essential.
* **Bounded occupation with a fixed number of copies.** A fixed cutoff $l_{\max}$ leaves a trigonometric polynomial. With $b$ ordinary copies its modes above $b\,l_{\max}$ vanish. The full rotor spectrum cannot appear under this restriction.

### Close and trace the paths

Assign independent closed oscillator traces to each elementary square, or plaquette, sharing the link geometry. Take $0<r<1$ as the occupation weight per quantum. Summing the two independent circular occupation numbers gives

$$
 \frac{\operatorname{Tr}(r^{\hat N}U_\theta)}
 {\operatorname{Tr}(r^{\hat N})}
 =\frac{(1-r)^2}{1-2r\cos\theta+r^2}
 =\frac1{1+\gamma(1-\cos\theta)},\qquad
 \gamma=\frac{2r}{(1-r)^2}.
$$

The limit at fixed $r$ is justified since level traces are bounded in absolute value by $l+1$ for products of contractions. For $b$ independent copies take the $b$th power, called $w_b(\theta)$. The old geometry kernel already uses $b\ge3$ to integrate shapes. Reusing that multiplicity is a concrete choice. Its ground-state overlap does **not** require occupation summation, separate square traces or the assigned weights. A doubled response is available in geometry's linear response. To use a charge-two trace below we further assume an oscillator tower transforming by twice the angle.

A different realization cross-checks the same weight. Take one complex Gaussian at each corner with positive precision $I-\kappa H$, where $H$ is the Hermitian adjacency of the four-cycle with phased edges. For $0<\kappa<1/2$ the determinant is $1-4\kappa^2+2\kappa^4(1-\cos\theta)$. Dividing its inverse by its zero-angle value gives the preceding factor with $\gamma=2\kappa^4/(1-4\kappa^2)$. The symbolic determinant and 384 direct matrices agree within $6.3\times10^{-14}$. This construction belongs to the established family of [boson-induced lattice gauge models](https://arxiv.org/abs/math-ph/0305058). Our question concerns its realization and failure modes with the project's specific clocks.

## 4 · The transfer test

Let $\lambda_n=\widehat w_b(n)/\widehat w_b(0)$ for normalized angular integration, $n$ an integer flux, and use $n\ge0$ by reflection. These coefficients are positive by convolution of geometric series and at most one. The energy above the zero mode in one time step $\tau$ is $-\log\lambda_n/\tau$.

| Ordinary copies | Normalized coefficient | Leading $1-\lambda_n$ as $\delta=1-r\to0$ |
|---|---|---|
| 1 | $r^n$ | $n\delta$ |
| 2 | $r^n[1+n(1-r^2)/(1+r^2)]$ | $n^2\delta^2/2$ |
| 3 | $r^n[1+(3n(1-r^4)+n^2(1-r^2)^2)/(2(1+4r^2+r^4))]$ | $n^2\delta^2/6$ |

For example, set $u=r^2$. The three-copy coefficient before normalization is proportional to $r^n\sum_{j\ge0}{j+2\choose2}{j+n+2\choose2}u^j$. Summing the differentiated geometric series gives the displayed ratio. The zero mode is always exactly one after normalization. With one copy even a different time scaling that keeps the first gap finite leaves the linear law $|n|$. It fails the doubling test.

For every integer $b\ge2$, substitute $\theta=\delta x$. The scaled normalized weight approaches density proportional to $(1+x^2)^{-b}$ on the line. For $r\ge1/2$ the inequality $1-\cos\theta\ge2\theta^2/\pi^2$ on $[-\pi,\pi]$ gives an integrable bound also after multiplication by $x^2$. The ratio of second moment to mass is $1/(2b-3)$ by integration by parts. Dominated convergence applied to $(1-\cos(n\delta x))/\delta^2$ yields

$$
 \lim_{\delta\downarrow0}\frac{1-\lambda_n}{\delta^2}
 =\frac{n^2}{2(2b-3)} .
$$

For two and three the polynomial cancellations and fixed-mode limits are checked in Lean. The corresponding log limits follow from $-\log(1-x)/x\to1$. The all-$b$ integral argument is written mathematics.

## 5 · When the compact Hamiltonian follows

Use spatial spacing $a$, fixed finite spatial lattice and target coupling $g>0$. Supply separate time and space parameters

$$
 (1-r_t)^2=(2b-3)g^2\tau/a,\qquad
 \gamma_s=\tau/(b g^2 a).
$$

For small $\tau$, each time-space face produces energy $g^2n^2/(2a)$. The spatial energy $-\log w_b(\theta)/\tau$ tends uniformly to $(1-\cos\theta)/(g^2a)$. The reciprocal coefficients reflect **this matching choice**. A distinct spatial calibration can change the wave speed.

In the uniform-link limit expand each temporal weight in integer modes. Each temporal link integrates $e^{i\varphi\,\mathrm{div}\, n}$ and therefore selects zero integer divergence. This is Gauss's law without charged sources. The script integrates all 81 flux assignments from $-1,0,1$ around one oriented square. Exactly the three constant circulations survive. Matter insertions would require a changed constraint.

On the resulting physical Hilbert space of square-integrable functions of spatial link angles, the generator is

$$
 H=\frac{g^2}{2a}\sum_{\ell}(-i\partial_{\theta_\ell})^2+
   \frac1{g^2 a}\sum_p(1-\cos\theta_p).
$$

This is the familiar [compact Abelian lattice Hamiltonian with Gauss constraints](https://arxiv.org/abs/1806.08797). To specify convergence, let $K_\tau$ be the diagonal temporal transfer on divergence-free fluxes and $V_\tau$ the spatial energy. Use $e^{-\tau V_\tau/2}K_\tau e^{-\tau V_\tau/2}$. These are contractions, strongly continuous at zero. The difference quotient tends to $-H$ on finite Fourier sums by the fixed-mode limit and uniform spatial limit. Those sums are a core for the diagonal energy and remain a core after the bounded spatial perturbation. The contraction product theorem then gives the strong Euclidean semigroup limit at fixed spatial graph. Splitting the temporal factor instead gives the same nonzero single-step spectrum.

**Order matters.** First take level-preserving transport at fixed path and $r<1$, then the uniform measure at fixed graph, then continuous time at fixed spatial regulator. The mean total occupation at zero angle is $2b r_t/(1-r_t)$, which diverges along the last limit. Fixed losses per level keep the effective $r_t$ away from one. No uniform finite-resource approximation for the entire construction is asserted.

For $a=1$, $g=0.83$, $b=3$ the predicted single-link unit energy is 0.34445. A physical spatial square has four links carrying the same flux. Its target Hamiltonian on integer $n$ has diagonal $2g^2 n^2+1/g^2$ and adjacent entries $-1/(2g^2)$. The first excitation gap from direct diagonalization was 1.8198420. The transfer test uses $\lambda_n^2$ on each side of the spatial multiplication operator. Cutoffs 10 and 20 agreed within $10^{-8}$ for these gaps.

| Time step | Energy ratio | Unit energy | Physical square gap |
|---:|---:|---:|---:|
| 0.04 | 3.792714 | 0.504830 | 2.359956 |
| 0.0025 | 3.988930 | 0.371984 | 1.911949 |
| 0.00015625 | 3.999343 | 0.350801 | 1.841168 |
| $6.10352\times10^{-7}$ | 3.9999975 | 0.344837 | 1.821145 |

An accurate ratio can coexist with a biased energy scale. The independent gap check matters.

## 6 · The film's hidden half-turn survives in the electric energy

Use the same $r$ for all factors on a temporal face. For a list of positive integer windings $Q$, set

$$
 W_Q(\theta)=\prod_{q\in Q}\frac1{1+\gamma(1-\cos q\theta)}.
$$

The choices 1 and 2 correspond to the circular excitation and the doubled geometry readout in the previous work. This list specifies new trace sectors. It is independent of the number of smooth planes. A common divisor $d>1$ gives period $2\pi/d$, killing all fluxes outside $d\mathbb Z$. A greatest common divisor of one is insufficient to recover Maxwell dynamics.

| Windings | Limiting $(1-\lambda_n)/\delta^2$ for fixed $n\ge0$ | Limiting energy ratio $E_2/E_1$ | Numerical ratio at $\delta=1/1280$ |
|---|---|---:|---:|
| 1 | diverges for $n>0$ | 2 | 2.000000 |
| 1, 1 | $n^2/2$ | 4 | 3.996877 |
| 1, 2 | $1$ for $n=1,2$ | 1 | 1.000000 |
| 1, 1, 1 | $n^2/6$ | 4 | 3.999999 |
| 1, 1, 2 | $n^2/10$ | 4 | 3.999994 |
| 1, 2, 2 | $n^2/16+(9/32)(1-(-1)^n)$ | **0.4** | **0.4000002** |
| 2 or 2, 2, 2 | odd modes absent | undefined | absent |

Here $E_n=-\log(\lambda_n)/\tau$ and $\delta=1-r$. The numerical column uses 65,536 angle samples at the same $r$ for every row. The previous table uses a separate time scaling. The doubled-only control has zero transfer eigenvalue at odd flux, so its unit gap is not finite.

### Why doubling costs less in the last mixed model

Write $P(\theta)=[1+\gamma(1-\cos\theta)]^{-1}$. For $P(\theta)P(2\theta)^2$ two neighborhoods need separate treatment. Around zero set $\theta=\delta x$. The limiting profile is

$$
 f(x)=\frac1{(1+x^2)(1+4x^2)^2},\quad
 \int f\,dx=\frac{2\pi}9,\quad \int x^2 f\,dx=\frac\pi{36}.
$$

Thus the ordinary second moment contributes $n^2/16$. Near $\pi$ write $\theta=\pi+\delta x$ on the circle. The ordinary factor is asymptotic to $\delta^2/4$. Both doubled factors are resonant. Their squared limiting profile integrates to $\pi/4$. The secondary mass relative to the main peak is therefore $9\delta^2/32$. At the half-turn the Fourier observable is $(-1)^n$. Dividing by the time scale $\delta^2$ leaves a finite cost for odd flux.

For rigor split the circle into fixed small neighborhoods of zero and $\pi$ plus their complement. The latter has weight $O(\delta^6)$. At zero use the previous quadratic cosine bounds separately for both charges, including the factor $x^2$ for the numerator. At $\pi$ the ordinary factor divided by $\delta^2$ is bounded, and the other two give an integrable envelope proportional to $(1+x^2)^{-2}$. The stated integrals follow by partial fractions. Hence the limiting coefficient is $5/8$ for flux one and $1/4$ for flux two. No common rescaling of time removes the ratio $2/5$.

With two ordinary factors and one doubled factor, the relative mass near $\pi$ is only $O(\delta^4)$. The main profile $(1+x^2)^{-2}(1+4x^2)^{-1}$ has mass $5\pi/18$ and second moment $\pi/18$, yielding $n^2/10$. Both mixed models allow all integer fluxes. Only one clears the electric energy test. Matching the spatial term would require a separate calibration. In particular a doubled spatial factor generates $1-\cos(2\theta)$, with four times the small-angle stiffness of an ordinary factor.

### A second proof for the first two modes

After dropping common factors, the single-charge Fourier sequences are $r^{|m|}$ for one copy and $r^{|m|}(1+|m|h)$ for two, $h=(1-r^2)/(1+r^2)$. Let $A=1$ for a repeated ordinary factor, $B=1$ for a repeated doubled factor, otherwise zero, with $A+B\le1$. Then

$$
 C_n=\sum_{j\in\mathbb Z}r^{|n-2j|+|j|}
 (1+A|n-2j|h)(1+B|j|h),\qquad \lambda_n=C_n/C_0 .
$$

For $n=0,1,2$ split at $j=0$ into $j=-k$ and $j=k+1$, $k\ge0$. Put $q=r^3$, $L=1-q$. Summing the geometric series and its derivative gives $D_n=(1+r^2)L^2C_n$ with

$$
 D_n=(1+r^2)L(r^n+r^{3-n})+
 (1-r^2)\left[A\{r^n(2q+nL)+r^{3-n}(2-nL)\}
 +B(r^nq+r^{3-n})\right].
$$

When $A=B=0$, $D_1=D_2$ for all $r$. For the other two cases factor $(1+r)(1-r)^3$ from each $D_0-D_n$. At $r=1$ the remaining pair of polynomials evaluates to $(1,4)$ for $A=1$, and $(5,2)$ for $B=1$. The corresponding log-gap ratios have the same limits since both normalized coefficients tend to one. This polynomial proof is the one checked in Lean. The two-neighborhood proof explains the mechanism and extends it to every fixed flux.

## 7 · What passes the project's gravitational clock test

In the ordinary three-copy branch, linearize about the flat configuration after the continuous-time limit. The quadratic electric and magnetic coefficients in canonical units are $\alpha=g^2$ and $\beta=1/g^2$. Consequently $(\alpha D)\times(\beta B)=D\times B$ for every state. This is the local electromagnetic momentum test in §133 of the project's tensor calculations. The script rebuilds the 21 preparations, finds rank 19 in the space of symmetric six-component energy Hessians, and checks the inferred coefficients. A 10% magnetic mistuning leaves a maximum discrepancy of 0.1 on the same data. That control makes explicit how much of the agreement follows from the calibration. This test does not measure the value of $g$.

The forward spatial difference has symbol $d_i=e^{ik_i a}-1$. The curl matrix squared in the sense $C^\dagger C$ has one gauge eigenvalue zero and two transverse eigenvalues $|d|^2$, so

$$
 \omega^2=\frac4{a^2}\sum_{i=1}^3\sin^2(k_i a/2).
$$

The test checked all 511 nonzero momenta on a periodic $8^3$ lattice. These are classical small oscillations. The existence of massless quantum particles at fixed coupling is a stronger question.

**A wave the original single plane forbids.** Use the nonlinear compact equations in the sector varying only along $z$, set $\theta_i=aA_i$, and start from the $t=0$ data of $A_x=\cos z\cos t$, $A_y=\sin z\sin t$, $A_z=0$. Gauss's law holds since both components are transverse. For each component integrate

$$
 \ddot\theta_j=\big[\sin(\theta_{j+1}-\theta_j)-\sin(\theta_j-\theta_{j-1})\big]/a^2
$$

with spatial period $2\pi$. The comparison continuum field has $\langle E\cdot B\rangle=-\cos(2t)/2$. At $t=1.4$ the target is 0.47111117. The discrete curl for this diagnostic uses centered differences.

| Sites along $z$ | Max error in potential or velocity | Mean $E\cdot B$ |
|---:|---:|---:|
| 16 | 0.0102881 | 0.4555644 |
| 32 | 0.00231075 | 0.4673043 |
| 64 | 0.00056005 | 0.4701644 |
| 128 | 0.00013889 | 0.4708748 |
| 256 | 0.00003465 | 0.4710521 |

Errors decrease by about four per halving. The evolution here uses the derived effective compact Hamiltonian. It is a separate test from the oscillator overlaps and a single-square transfer calculation. There is no end-to-end simulation of a microscopic quantum spacetime.

## 8 · Decision for UnifiedTheory

**Retain the sign-sensitive probe.** A doubled-only transfer erases odd fluxes. A single ordinary trace mixed with two doubled ones preserves odd flux but charges it an extra energy. Measuring the first and second flux gaps on the same apparatus distinguishes these cases from Maxwell's quadratic law without knowing the unit of time. The competing models would look similar if observed only at infinitesimal phase.

**The most important missing derivation is the rule for transport.** The original real vacuum supplies a metric response and no phase. A complete, unfiltered sequence of changes of basis cancels. A level-preserving probe sees a rotation. The next decisive test is to start from a Hamiltonian for the actual markers and calculate whether they remain in the relevant levels during circulation while occupation grows. An amplitude loss fixed away from one fails. The model also needs an explanation of the independent face traces, link degrees of freedom and time versus space calibration.

**What remains separate.** This extension generates an effective compact Abelian field under the stated assumptions. It supplies no common dynamical metric, universal Newton coupling, observed charge assignment, interacting spatial continuum limit, or preferred fine-structure constant. A link phase changes with its endpoint frames. The film's question about an everywhere nonzero, gauge-invariant clock on a capped history would require an additional physical reference and global control. Neither a local phase nor the flux test answers that question.

## Verification boundary

The 32 declarations below were checked with Lean 4.28.0. All dependencies reported by the checks were among the standard Lean axioms.

* [ShapePlaneMaxwell](UnifiedTheory/Audit/ShapePlaneMaxwell.lean) · [9 checks](scripts/CheckShapePlaneMaxwell.lean) cover the algebra of one and two simple forms, vacuum minors, contraction, full rank, the explicit pivot, a wave identity and the coefficient product.
* [ShapeLoopTransfer](UnifiedTheory/Audit/ShapeLoopTransfer.lean) · [12 checks](scripts/CheckShapeLoopTransfer.lean) cover equal side overlap, phase components, the moment bound, kernel identities and the fixed-mode limit for two copies.
* [MarkerTriple](UnifiedTheory/Audit/MarkerTriple.lean) · [6 checks](scripts/CheckMarkerTriple.lean) cover the finite difference, factorization, continuity and all fixed-mode limits for the three-copy coefficient, plus strict loss for the unit mode.
* [ClockChargeMix](UnifiedTheory/Audit/ClockChargeMix.lean) · [5 checks](scripts/CheckClockChargeMix.lean) cover equality for one of each winding, the two mixed gap factorizations and both limits of their ratios.

The Lean files start from explicit algebraic functions. The derivation of their coefficients from oscillators, Haar convergence, variational argument, logarithmic and operator limits, mixed-charge asymptotics for general flux, and physical identifications are written arguments or assumptions. The script supplies symbolic and numerical checks, including failures. No experimental data are used.
