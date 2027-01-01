# Moving shapes and the magnetic energy of a square

18 December 2026 · UnifiedTheory · [Run the checks](scripts/collective_shape_motion.py) · [Numerical record](data/collective_shape_motion.json) · [Previous obstruction](MOVING_MARKER_QUANTA.md) · [Film analysis](CLOCK_FILM_UNIFIEDTHEORY.md)

**A constrained family passes the electric test at unit shape mobility. Its scalar overlap supplies a magnetic term through closed loops.** In this construction there is no oscillator ring on a purely spatial square. There are still auxiliary oscillators on squares spanning time. The magnetic coefficient depends on how many internal bends a link contains per unit time resolution. The ratio of electric and magnetic coefficients remains a calibration.

At $g=0.83$ the predicted first gap of one physical square is $1.819842$ in units of $1/a$. Keeping all four fluxes independent gives $1.820548$ at nine bend pairs per link. The first finite-step correction predicts the discrepancy to within $10^{-6}$ in this calculation. A second time calibration gives a different limiting gap, $1.518571$. A test based only on doubling the electric flux would miss this difference.

## 1 · What the film asks us to compare

In [The Clock With One Button](CLOCK_FILM_UNIFIEDTHEORY.md), changing the separation of two points rules out a common rigid correction. In the spherical example the change from $93.32336^\circ$ to $86.67664^\circ$ forces a miss of at least $3.32336^\circ$ on one member of the pair. A second diagnostic asks what an integer winding retains after averaging a clock. Both matter here. A constant total angle can coexist with a moving local frame that costs energy. Conversely a small angular preference can survive repeated averaging if it travels all the way around a closed square.

The [independent-marker calculation](MOVING_MARKER_QUANTA.md) tested a shape free to move in two directions. Even with number-preserving parallel transport, its curvature couples to local circular occupation. At unit mobility it misses the absolute electric energy as the time step goes to zero. Here we change the allowed shape motion. We keep the coefficient of the induced shape Laplacian equal to one. The imposed correlation is the main new physical assumption.

### Three moving points, two fixed products

Use the [disk shape coordinate](SHAPE_PLANE_MAXWELL.md) $z$, with half-plane coordinate $u+iv=i(1+z)/(1-z)$. In a radial choice of frame the one-form, edge phase and ground overlap are

$$
 A=-\frac{\operatorname{Im}(\bar z\,dz)}{1-|z|^2},\qquad
 U_{ji}=\frac{|1-\bar z_j z_i|}{1-\bar z_j z_i},\qquad
 h_{ji}^2=\frac{(1-|z_j|^2)(1-|z_i|^2)}{|1-\bar z_j z_i|^2}.
$$

Take $k=1/\sqrt2,\ r=\sqrt k$ and $|t|\le d=0.12<-\log r$. Each cell follows

$$
 O=0\ \to\ A_1=r e^t e^{i\lambda}\ \to\ B=r e^{-t}\
 \to\ C=r e^t e^{-i\lambda}\ \to\ O .
$$

Here $t$ is an internal displacement. The bend $\lambda$ is a static label during the auxiliary trace and is integrated on the circle. On every moving site $A(\partial_t)=0$. The two interior values of $\bar z_j z_i$ both equal $k e^{i\lambda}$. The two outer edges have unit phase. Every hopping phase is independent of $t$ and the loop has phase

$$
 W(\lambda)=\frac{1-k e^{-i\lambda}}{1-k e^{i\lambda}} .
 \tag{1}
$$

This is the earlier fixed-side *angle* with the substitution $\lambda=2\phi$. The paths have different lengths and different statistical weights. At $\lambda=\pi/3$ the angle is $1.516673$ radians throughout. The product of overlaps is $0.025108$ at $-d$, $0.031689$ at zero and $0.005720$ at $d$. The motion is detectable by the scalar probe.

For a radial edge with fixed azimuth difference $\gamma$ and radius product $p$, its phase derivative is $\sin\gamma\,dp/|1-p e^{i\gamma}|^2$. Exact invariance forces a constant product on every noncollinear, nonzero edge. The ratios of new to old radii must alternate $s,1/s$. On a connected bipartite graph this gives one positive scale parameter, bounded by the disk. An odd cycle gives $s=1/s$ and freezes it. Pins and collinear edges impose no such constraint. This classifies exact edge preservation for radial motions in this frame. General nonradial motions and cancellation in a particular state are separate questions.

### Why all oscillator levels separate

Write $p=k e^{2t}$, $q=k e^{-2t}$ and $D=|1-k e^{i\lambda}|^2$. Multiplication of the four overlaps and restriction of the hyperbolic metric give

$$
 h_{\rm cell}=\frac{(1-p)^2(1-q)}{D},\qquad
 ds^2=\left(\frac{8p}{(1-p)^2}+\frac{4q}{(1-q)^2}\right)dt^2.
 \tag{2}
$$

Use Dirichlet ends in $t$, the intrinsic Laplacian in $s$, and the scalar potential $-3\log h_{\rm cell}$. This specifies quantization on the constrained curve. A stiff potential in a higher-dimensional ambient space can give extra terms. We have not taken that limit. Each link pays its scalar cost once, including when the link occurs in multiple faces.

Use the [balanced position and momentum exchange](SHAPE_OSCILLATOR_EXCHANGE.md) and the frame-following derivative $d-imA$ with local charge $m=n_+-n_-$. The oscillator frame changes with the site. In this prescription transport is applied before forming the shape kinetic energy. All pulled-back connection components vanish and all the phased hopping matrices are constant in the displacements. Consequently at fixed bends, including shared displacements across faces, the operator is the tensor sum

$$
 G_{\rm radial}\otimes I + I\otimes F_{\rm rings}(\lambda)
 +3\sum_{\rm cells}\log D(\lambda)\,I .
 \tag{3}
$$

Here $G_{\rm radial}$ contains $-\kappa\,\partial_s^2$ and $-3\log[(1-p)^2(1-q)]$ per cell. The same separation holds with any bend-independent scalar interactions in $G_{\rm radial}$ having a finite heat trace. The commuting factors separate in the full bosonic trace for every $\kappa>0$, including $\kappa=1$. No occupation cutoff or slow-motion limit appears in (3). The unfiltered laboratory derivative and averaging a completed kinetic energy are different operators. Their extra terms in the previous study are not removed by this proof.

## 2 · How much angular bias survives

Start with independent uniform $d\lambda/(2\pi)$ before scalar weighting and intrinsic arclength on each constrained curve. We do not assign a kinetic energy to $\lambda$. Equation (3) leaves the one-bend probability $D^{-3}d\lambda/(2\pi Z)$ after tracing the radial part and removing constants. Absorbing $D^3$ into the starting measure would change the answer.

Let $w=k^2$ and $c_n=\mathbb E W^n=c_{-n}$. In the next calculation $z=e^{i\lambda}$ is a unit-circle integration variable. Taking the constant coefficient of $(1-k/z)^{n-3}(1-kz)^{-n-3}$ gives

$$
 Z=\frac{1+4w+w^2}{(1-w)^5},\quad Zc_1=\frac{1+3w}{(1-w)^5},
 \quad Zc_2=\frac{1}{(1-w)^5}.
$$

For example, the coefficients of $w^j$ in the three series are $[(j+1)(j+2)/2]^2$, $(j+1)^2(j+2)(j+3)/6$ and $\binom{j+4}{4}$. At $w=1/2$ this gives $Z=104$, $c_1=10/13$, $c_2=4/13$. For $n=j+3$,

$$
 104c_{j+3}
 =\sum_{\ell=0}^j(-1/2)^\ell {j\choose\ell}{j+5+\ell\choose\ell}
 =2^{-j}\sum_{m=0}^j(-1)^m{j\choose m}{j+5\choose m}.
$$

To obtain the last sum, expand the last binomial in the first sum as $\sum_m{j+5\choose m}{\ell\choose m}$ and sum over $\ell$. The result is the constant coefficient of $(1+z)^5[(z-z^{-1})/2]^j$. Its absolute value is at most $32\,\mathbb E|\sin\lambda|^j$ under uniform angles. For $j=2l$ the moment is $\binom{2l}{l}/4^l$, bounded by $1/\sqrt{l+1}$ by induction. Use the preceding even moment for odd $j$. Thus

$$
 |c_{j+3}|\le(4/13)\min(1,\sqrt{2/(j+1)}).
$$

For $2N$ independent cells on each oriented spacetime link let $b_m=c_m^{2N}$, $\delta=b_1=(10/13)^{2N}$. Convolution gives density $f_N$ relative to uniform circle measure. For $N\ge2$,

$$
 f_N(\theta)=1+2\delta\cos\theta+R_N(\theta),\qquad
 \|R_N\|_\infty\le 2\sum_{m\ge2} b_m\le10(4/13)^{2N}.
 \tag{4}
$$

Indeed $\sum_{l\ge1}\min(1,2/l)^2\le4$ by integral comparison. The higher modes together are $O(\delta^\nu)$ with $\nu=\log(4/13)/\log(10/13)>4$. These are small absolute errors. The first harmonic is deliberately kept.

## 3 · A model with oscillator rings only across time

Fix a finite, simple, bipartite spatial graph, for instance a finite box of the cubic lattice with open boundary. Include **all** simple four-cycles as spatial squares. This last convention matters on a small periodic graph. Let $E$ denote the spatial edges, $P_4$ the unoriented squares and $a$ the spacing. Use $x=\tau/a$ as time step. In units of $1/a$ let

$$
 x=2 g^2 f\,\delta^4,\qquad \beta_B=2\delta^4/x=1/(g^2 f),\qquad f>0 .
 \tag{5}
$$

The symbol $f$ here is a constant time multiplier, distinct from the density $f_N$. Set $f=1$ for the matched Maxwell coefficient. We keep $\kappa=1$ while varying $N$. This changes the relation between $N$ and $x$ used in the earlier almost-uniform construction. There is no change of time units after measuring the energies.

For each time-spanning square concatenate four links into a balanced oscillator ring with $L=32N$ sites, one copy for each face. Orient reversals by conjugation. Choose auxiliary frequency and inverse temperature one, $J=1/[2\cosh(\alpha/L)]$, $\alpha=-\log(1-g\sqrt x)>0$ for small $x$. At total angle $\theta$ the two one-particle spectra are

$$
 \epsilon_{j,\pm}=1-\frac{\cos((2\pi j\pm\theta)/L)}{\cosh(\alpha/L)},\qquad 0\le j<L.
$$

There is no explicit spatial face weight. The spatial link densities (4) still enter, once per link per slice. This is an anisotropic microscopic model. For context, compact Abelian Gauss constraints are described by [Kaplan and Stryker](https://arxiv.org/abs/1806.08797) and auxiliary boson induction by [Budczies and Zirnbauer](https://arxiv.org/abs/math-ph/0305058). The mechanism below uses the scalar density as well as the oscillator determinant.

**Conditional result.** On the divergence-free flux sector, the normalized Euclidean transfer at a fixed positive elapsed time converges strongly to the semigroup of

$$
 aH=\frac{g^2}2\sum_{e\in E} n_e^2+
       \beta_B\sum_{p\in P_4}(1-\cos\Theta_p).
 \tag{6}
$$

Here $n_e\in\mathbb Z$ is the Fourier index on link $e$ and $\Theta_p$ is the signed sum of its four link angles. The transfer suppresses the complement in this limit. Low excitation gaps converge as well. The additive energy convention is specified below. This statement takes a time limit at **fixed spatial graph**.

### Proof, first reduce the temporal rings

Let $\mu_m$ be the Fourier coefficient of a temporal face weight divided by its zeroth coefficient. It is real, even, at most one and nonnegative. To see the last property expand the log partition function as $\sum_{l\ge1}\operatorname{Tr}e^{-lK}/l$ for the positive one-particle matrix $K$. Expanding the hopping exponential counts closed walks with positive coefficients for each winding. Exponentiating preserves nonnegativity and all sums converge at each finite positive gap. Alternatively the leading expression alone below suffices up to a negligible operator error.

The [ring determinant bound, equations (5) to (7)](SHAPE_OSCILLATOR_EXCHANGE.md) gives, uniformly in integer $m$, with $h=|m|$,

$$
 \mu_m=e^{-h\alpha}(1+h\tanh\alpha)+O(Le^{-L}).
 \tag{7}
$$

The error here is absolute, by the uniform relative bound before Fourier transformation and normalization. It is smaller than $\delta^8$ asymptotically. On each fixed flux,

$$
 -\frac{\log\mu_m}{x}=\frac{g^2 h^2}{2}
   +g^3\sqrt x\left(\frac{h^2}{2}-\frac{h^3-h}{3}\right)+O_m(x).
 \tag{8}
$$

This follows by expanding $h\alpha-\log(1+h\tanh\alpha)$ and $\alpha=-\log(1-g\sqrt x)$. Thus the absolute unit electric energy tends to $g^2/2$.

### The actual transfer before imposing Gauss's law

Work on $\ell^2(\mathbb Z^E)$ after Fourier transformation from uniform spatial angles. Define the positive multiplier $D_s$ in angle space by $\prod_e f_N(\theta_e)$. It acts by convolution with kernel $\prod_e b_{n'_e-n_e}$ in flux space. Integration over independent temporal links gives a diagonal operator

$$
 K_N(n)=\prod_e\mu_{n_e}\prod_{v} b_{(\partial n)_v},
 \tag{9}
$$

where $\partial n$ is the signed vertex divergence. Indeed a temporal link occurs once with each incident flux, signed by orientation. Its integral is exactly the indicated Fourier coefficient. The physical symmetric transfer on uniform angle space after splitting the spatial density is $S=D_s^{1/2}K_N D_s^{1/2}$. Work with $R=K_N^{1/2}D_sK_N^{1/2}$, which has the same nonzero eigenvalues. For powers, $S^j=D_s^{1/2}K_N^{1/2}R^{j-1}K_N^{1/2}D_s^{1/2}$ for $j\ge1$.

Let $P$ project onto $\partial n=0$ and $Q=1-P$. Use the block notation

$$
 R=\begin{pmatrix}B&C^*\\ C&F\end{pmatrix}.
$$

On $Q$ at least two divergences are nonzero since their sum vanishes. Hence $\|K_N Q\|\le\delta^2$. As $\|D_s-I\|=O(\delta)$, $\|F\|,\|C\|=O(\delta^2)$. On $P$ a nonempty spatial change must contain a cycle. Each occupied link contributes $O(\delta)$ in absolute Fourier sum, so $\|B-PK_N P\|=O(\delta^4)$. Constants can depend on this fixed graph.

For any trial eigenvalue $z=1+O(x)$ eliminate the $Q$ component. The effective operator on $P$ is

$$
 M(z)=B+C^*(z-F)^{-1}C
      =B+C^* C+C^* F C+O(\delta^8).
 \tag{10}
$$

The resolvent expansion follows in norm from the displayed bounds. Projecting onto $P$ before multiplying the transfers would discard the second and third terms.

### Count the surviving changes

A spatial convolution in (10) carries the signed change of flux on each edge. At an intervening time slice the factors $b_{\partial n}$ in (9) carry the vertical currents required to balance that change. Their sign can be chosen consistently since $b_m=b_{-m}$. Initial and final divergences vanish. The collection is a conserved integer current on a strip. The two endpoint square roots of $K_N$ contribute only electric factors. The intermediate $Q$ slices require at least one vertical current at each cut.

With unit currents, a nonempty balanced configuration with at most six edges is a single directed simple cycle. A directed decomposition has no length-two return on a single signed edge, and two nonempty cycles would require eight edges. Bipartiteness excludes odd lengths. A higher harmonic costs $O(\delta^\nu)$ and any occupied edge needs at least three others in its component. Such terms are $O(\delta^{\nu+3})=o(\delta^6)$ by (4), including their absolute sums. Larger supports cost $O(\delta^7)$ or less. Only three spatial layers occur in the displayed part of (10), so this counting is on a fixed finite graph.

Each spatial four-cycle gives the two opposite unit shifts, equivalently $2\cos\Theta_p$. Each spatial edge gives a vertical four-cycle with two orientations and zero net shift. There are no other four-cycles on this strip. A cycle is counted once, with its first and last spatial layers fixed by its temporal extent. A vertical square lies in $C^*C$. The same reasoning places six-cycles of temporal extent zero, one and two in the three successive terms. Intermediate electric factors on these paths equal $1+O_n(x)$ at fixed flux.

Let $T$ be the diagonal operator $g^2\sum n_e^2/2$. On any finite flux vector,

$$
 M(z)=I-xT+2\delta^4\left(|E|I+\sum_{p\in P_4}\cos\Theta_p\right)+o(x).
$$

Multiply each transfer by $\exp[-2\delta^4(|E|+|P_4|)]$. This removes the common vertical contribution and sets zero classical magnetic energy at zero curl. It changes no excitation gap. The resulting generator is (6). A square's term in this derivation comes from the small spatial link biases. The common vertical contribution is the effect of leaving and reentering the Gauss sector.

### Control of the limit and the spectrum

Here are details to guard against a fixed-mode expansion missing a competing low state. Write $H_0=aH$ from (6) on $P$, and $c=\beta_B(|E|+|P_4|)$. The diagonal operator $T$ has compact resolvent there, and the remaining finitely many shifts are bounded. The eigenvectors of $H_0$ have all polynomial flux moments in $\ell^2$. Indeed shifts preserve each polynomially weighted space and the eigenvalue equation for $T$ improves the weight by two powers at each iteration.

For such a vector the expansions extend in norm. For (7), Taylor-expand the leading $\mu_m$ itself in $\sqrt x$ through degree three. The remainder is bounded by $C x^2(1+|m|)^k$ for some fixed $k$ by differentiating the nonsingular expression with $e^{-h\alpha}\le1$. Products over fixed $E$ have the same kind of bound. For a factor $\sqrt{\mu_m}$ attached to a nontrivial cycle it suffices to use $1-\sqrt{\mu_m}\le1-\mu_m\le C x(1+m^2)$, by (7) and the elementary Taylor bound for $h\alpha\le1$, then the trivial bound outside. The neglected current sums are bounded in operator norm by their absolute sums.

For an eigenpair $(E_j,\psi_j)$ of $H_0$ take $z=1+x(c-E_j)$ and lift $\psi_j$ to the vector with $Q$ component $(z-F)^{-1}C\psi_j=O(\delta^2)$. Its residual for $R-z$ is $o(x)$ by (10). The block estimates give $\|R\|\le 1+O(x)$ by absorbing the cross term against half the $Q$ norm squared. Telescoping on each lifted vector over $\lfloor u/x\rfloor$ steps, then using density, proves strong convergence of the normalized powers at dimensionless time $u>0$ on $P$. On $Q$, already $\|RQ\|=O(\delta^2)$. Finally $K_N^{1/2}\to P$ strongly and $D_s^{1/2}\to I$ in norm, giving the same result for $S$.

For low spectral convergence, any normalized eigenvector of $R$ with eigenvalue $1+O(x)$ has $Q$ norm $O(\delta^2)$ and $P$ component $\psi$ satisfying $\|(I-PK_N P)\psi\|=O(x)$ on $P$. For nonzero integer flux, $1-(1+y)e^{-y}\ge c_0\min(y^2,1)$ with $y=|m|\alpha$, and $\tanh\alpha\le\alpha$. The uniform error in (7) is $o(x)$. Taking the largest component bounds $1-K_N(n)$ below on $P$ by $c_1\min(x|n|^2,1)$ outside zero, for small $x$. Thus low eigenvectors have uniformly small tails outside large fixed balls as $x\to0$. Subsequence limits preserve orthogonality and solve the limiting eigenvalue equation by testing (10) against finite flux vectors. Conversely the lifted quasimodes give the full limiting multiplicity by orthogonal spectral projection. Each finite-step $R$ is compact since the coefficients of the continuous temporal density vanish at infinity. This excludes extra limiting low levels.

## 4 · The six-edge prediction on one square

On the spatial graph $C_4$, orient all four edges cyclically. Physical flux is a single integer $n$. The target matrix has diagonal $2g^2 n^2+\beta_B$ and nearest off-diagonal $-\beta_B/2$. Put $u=\delta^2$. The first correction to the normalized low energies is the diagonal expectation in the target eigenstate of **$uH_1$**, where

$$
 H_1=4\sqrt{2f}\,g^4
 \left[\frac{|n|^2}{2}-\frac{|n|^3-|n|}{3}\right]
 -\beta_B(8I+12\cos\Theta).
 \tag{11}
$$

The first term follows from (8). For the second, count six-cycles in $C_4$ times the time line, up to time translation and reversal. Fix their minimum time to zero.

| Vertical edges | Horizontal paths | No winding | One winding up to orientation |
|---|---|---:|---:|
| Four | One edge at each end of a two-step rectangle | 4 | 0 |
| Two | Two paths of length two between opposite vertices | 4 | 4 |
| Two | Lengths one and three between adjacent vertices | 0 | 8 |
| **Total** | | **8** | **12** |

For the second row choose one of two opposite pairs, then choose the same or opposite two-edge route on each layer. In the last row choose one of four short edges and its layer. Each unoriented loop contributes twice and $2\delta^6/x=\beta_B u$. This yields (11) with the negative sign from converting transfer to energy. Products of disconnected four-cycles, the log correction, and finite electric factors on four-cycles contribute at smaller order.

For clarity, (11) is a low-level expansion. The cubic diagonal alone is unsuitable as a high-flux Hamiltonian. On rapidly decreasing vectors the preceding estimates give
$M(z)=I+x(c-H_0)-xu H_1+o(xu)$. For a simple eigenpair $(E,\psi)$ set $d=\langle\psi,H_1\psi\rangle$ and solve $(H_0-E)\chi=-(H_1-d)\psi$ on the orthogonal complement. The same weight argument gives rapid decrease of $\chi$. Lifting $\psi+u\chi$ at $z=1+x(c-E-ud)$ leaves residual $o(xu)$. Spectral isolation from the preceding argument gives the claimed energy $E+ud+o(u)$. The square's Jacobi eigenvalues are simple because the discrete Wronskian of two square-summable solutions is constant and vanishes at infinity. With degeneracy one would first diagonalize the correction inside the limiting eigenspace.

### Independent numerical checks

The [script](scripts/collective_shape_motion.py) builds (9) on four independent integer fluxes, including all nonzero divergences in the chosen box. It applies $R$ by four dense one-link convolutions and diagonal factors. The Fourier multipliers come from a grid of **all** thermal oscillator modes at each angle. There is no spatial face matrix or hard Gauss projection in that calculation. The target matrix and the six-cycle count are computed separately.

| $N$ | $x$ | Unit electric energy | $E_2/E_1$ on one link | Square gap | Gap minus predicted correction |
|---:|---:|---:|---:|---:|---:|
| 2 | 0.020706 | 0.389593 | 3.573316 | 2.724940 | 1.630796 |
| 4 | 0.00031117 | 0.349549 | 3.942280 | 1.958044 | 1.823913 |
| 6 | $4.6763\,10^{-6}$ | 0.345069 | 3.992833 | 1.836356 | 1.819913 |
| 7 | $5.7327\,10^{-7}$ | 0.344667 | 3.997488 | 1.825608 | 1.819851 |
| 8 | $7.0277\,10^{-8}$ | 0.344526 | 3.999120 | 1.821859 | 1.819843 |
| 9 | $8.6152\,10^{-9}$ | 0.344477 | 3.999692 | 1.820548 | 1.819842 |
| **Limit** | | **0.344450** | **4** | **1.819842** | **1.819842** |

These are dimensionless energies $aE$ at $g=0.83,f=1$. The two boxes were $|n_e|\le4,6$, dimensions 6,561 and 28,561. At $N=9$ their gaps differ by about $5.2\,10^{-7}$. The displayed correction uses a predicted gap slope $8.92527$ from (11), with no fit. The measured slope is $8.93$ to two decimals. The small step amplifies floating-point error in the log. Agreement past the box comparison is not a precision claim. At seven pairs the ground energy missed a 0.01 tolerance by giving 0.870124 against 0.884456. At nine pairs it is 0.882701. The predicted ground slope is $-22.18381$.

With $f=2$ the predicted gap is $1.518571$. At eight pairs the independent calculation gives $1.519635$ and the corrected value is $1.518572$. For exactly uniform spatial and temporal link priors with the same temporal ring, the magnetic term disappears and the limiting square gap is $2g^2=1.377800$.

## 5 · Two attempts to break the construction

### A. Static error, exact coordination retained

Hold the time sequence (5) fixed at its original values. Change the common product $k$ while keeping reciprocal motion. The separation (3) survives exactly. The first Fourier coefficient becomes

$$
 \rho(w)=\frac{1+3w}{1+4w+w^2},\qquad
 \left.\frac{d\log\rho}{dw}\right|_{1/2}=-22/65,\qquad w=k^2 .
$$

Near $1/2$ this mode still dominates. One direct bound replaces the constant term for $j+3$ by the constant coefficient of
$(1+s z)^5[(1-w)(1+s z)(1-s/z)]^j$, where $s=\sqrt{w/(1-w)}$, divided by $Z(w)$. On the unit circle the squared modulus of the bracket is $1-4w(1-w)\cos^2\lambda$. Its $j$th absolute moment is $O((j+1)^{-1/2})$ uniformly nearby, by the Gaussian bound near the two zeros of the cosine and exponential decay elsewhere. Its prefactor $(1+s)^5/Z(w)$ and $c_2(w)$ are both $4/13$ at the reference point. A sufficiently small neighborhood preserves a tail exponent greater than four.

Consequently the ratio of the leading magnetic coefficient to the calibrated value is

$$
 \left(\frac{\rho(w)}{\rho(1/2)}\right)^{8N}.
$$

At $w=1/2+c/N$ this tends to $\exp(-176c/65)$. For $c=0.1$ that is $0.762793$. At $N=64$ the numerical factor is $0.762941$. A fixed small positive error sends the coefficient to zero. A fixed negative error makes the leading scale diverge, outside the finite-coefficient convergence proof. A shared product error $o(1/N)$ keeps the intended coefficient. With the **old** nearly uniform schedule $N\sim\log_2(1/x)$ the new magnetic coefficient would also tend to zero. Keeping explicit spatial oscillator rings would give their separate contribution.

### B. Moving error in a single nondegenerate bend

The following test isolates one temporal ring. It is stronger than observing that exact factorization breaks. Insert a probe cell held at $\lambda_*=\pi/3$ with the two outer radii $r e^{(1+\eta)t}$ and the middle radius $r e^{-t}$. Subtract its reference angle at $t=0$ from the external twist, for instance by a fixed inverse cell. Include all additional sites in $L=32N+O(1)$. All other motions separate as before. The diagnostic uses a specified nonzero bend. It does not average over a population of almost collinear defective bends.

Write $s$ for induced arclength on the same bounded interval. The residual twist is
$\Phi(t)=\arg W(\lambda_*;k e^{\eta t})-\arg W(\lambda_*;k)$ on a continuous branch. It satisfies

$$
 \partial_t\Phi=\frac{2\eta k e^{\eta t}\sin\lambda_*}{|1-k e^{\eta t}e^{i\lambda_*}|^2}.
$$

For small $|\eta|$, the arclength speed is bounded above and below, $|\Phi|\le C|\eta|$, and $|\partial_s\Phi|\ge c|\eta|$ with constant sign for $\eta\ne0$. All local radial connections still vanish. Let $Z_\eta(\theta)$ be the full heat trace of $H_\theta=-\partial_s^2+V(s)+F_\theta(s)$ with the actual local hopping phases, Dirichlet ends, and the bounded scalar potential from the overlaps. Distribute only the **external** twist uniformly using an $s$-independent frame change. Never discard derivative terms by gauging away an $s$-dependent twist.

**Any sufficiently small fixed nonzero error of this kind destroys the temporal electric limit at unit mobility.** In fact, let $\lambda_1$ denote the normalized first Fourier coefficient of $Z_\eta$. For $0<|\eta|\le\eta_0$ and $\big|\log(|\eta|)\big|=O(L)$,

$$
 1-|\lambda_1|\ \ge\ \frac{c}{1+L^6/\eta^2}.
 \tag{12}
$$

This rules out a finite $-\log|\lambda_1|/x$ whenever $\eta^2/(x L^6)\to\infty$, including a fixed defect. The logarithmic powers in this estimate are conservative.

**Proof.** In a sector of total occupation $m$, the pointwise ring energy is bounded below by
$c m\,\operatorname{dist}(\theta+\Phi(s),2\pi\mathbb Z)^2/L^2$
by the one-particle minimum. This bound uses eigenvalues at each $s$ and never differentiates their eigenvectors. For $m\ge L^2$, retain half the Dirichlet Laplacian. In the rest complete a square with the scalar multiplier $b(\theta+\Phi(s)-2\pi j)$, $b$ a suitable signed multiple of $\sqrt m/L$. Integration by parts contributes at least $c|\eta|\sqrt m/L$ since the derivative has one sign. This choice of branch works if any point is within $\pi/2$ of a multiple, after taking the total drift less than $\pi/4$. Otherwise the uniform potential lower bound already suffices.

The sector dimension of the oscillator at a fixed $s$ is at most $(m+1)^{2L}$. Min-max comparison with the retained half Laplacian bounds its trace by
$C(m+1)^{2L}\exp[-c|\eta|\sqrt m/L]$.
The scalar vacuum trace gives a uniform positive denominator. Above $m_0=\lceil L^8/\eta^2\rceil$, the exponent dominates $(2L+1)\log(m+1)$ since at threshold it grows as $L^3$ and $\log m_0=O(L)$. The tail for the first moment is bounded by a constant, by integrating the remaining exponential in $\sqrt m$. Hence $\langle m\rangle_\theta\le C L^8/\eta^2$ uniformly.

At a maximizing angle $\theta_*$ use its Gibbs state as a trial state at $\theta_*+v$. The expected first derivative vanishes (the variational bound applied with both signs suffices). The uniform external twist gives a second derivative bounded in norm by $2Jm/L^2$ sectorwise. Therefore

$$
 Z_\eta(\theta_*+v)/Z_\eta(\theta_*)\ge
 \exp[-Jv^2\langle m\rangle_{\theta_*}/L^2].
$$

The normalized angular density relative to Lebesgue measure is bounded by $M=C(1+\sqrt{\langle m\rangle_{\theta_*}}/L)$. At least half the probability lies outside an arc of radius $1/(4M)$ about the argument of the first moment. Integrate $1-\cos v\ge2v^2/\pi^2$ there. This gives (12) without assuming reflection symmetry. A fair mixture with the reflected probe obeys the same bound.

**A sufficient small-error regime.** In the other direction, $|\eta|\sqrt{L/x}\to0$ preserves the electric limit for the reflected mixture. Divide the full weight by the scalar heat trace and compare to the frozen oscillator trace $Z_F(\theta)$ with reference phases. The [Golden–Thompson and Gibbs inequalities](https://arxiv.org/pdf/1109.5889#page=5) can first be applied in finite occupation sectors for the upper bound and to the product Gibbs state for the lower bound. All energy expectations are finite at each positive gap.

* The upper bound is a scalar heat-diagonal average of $Z_F(\theta+\Phi(s))$. The derivative of the leading log-weight in the [frozen comparison](MOVING_MARKER_QUANTA.md) is $O(1/\sqrt x)$ uniformly, with a separate uniform $O(Le^{-L})$ log remainder. Thus the upper ratio is at most $1+o(1)$.
* For the product lower bound only two hopping phases change, by $O(|\eta|)$. Express each hopping cost using $J|a_j-Ua_i|^2$ and the unchanged diagonal mass. In the reference thermal state the expected squared edge difference is bounded by a constant. Indeed the total mean energy is at most $2L$ since $\epsilon/(e^\epsilon-1)\le1$, and the edges are equivalent after a fixed rephasing. Each local occupation is $O(L/x)$ by the [diagonal resolvent estimate](MOVING_MARKER_QUANTA.md). Cauchy–Schwarz bounds the change of mean energy by $C(|\eta|\sqrt{L/x}+\eta^2 L/x)=o(1)$. This gives a uniform lower ratio $1-o(1)$.

For the even mixture the uniform relative comparison survives in the integral of the **nonnegative** loss $1-\cos(n\theta)$ as well as its normalization. This suffices for the fixed-flux generator. The two bounds leave a gap in powers of $L$ near $|\eta|\sim\sqrt x$. They concern one temporal probe and do not establish robustness of every imperfect link in an interacting lattice.

### C. The film's half-turn as a control on the magnetic term

Insert a random sign **once per completed spacetime link**. The same sign is seen by every face using that link. Write $p$ for the probability of adding $\pi$, independently between links, and $v=1-2p$. Integrate the sign as part of the link prior, before conditioning on the effective phase. The oscillators still couple to a full charge-one circle. This control changes the law of the links. A readout that replaces each angle by twice itself is a different operation.

The new angular density is $(1-p)f_N(\theta)+p f_N(\theta-\pi)$. Thus

$
 \widetilde b_m=[1-p+p(-1)^m]b_m .
$

All odd coefficients lose a factor $v$ on each link. All even coefficients survive. The shortest closed unit current now has weight $v^4\delta^4$. Both the vertical constant and spatial cosine change by $v^4$, so choose the corresponding common subtraction. At the original matched step the electric part of (6) is unchanged and its magnetic part becomes

$
 \frac{(1-2p)^4}{g^2}\sum_{p'\in P_4}(1-\cos\Theta_{p'}).
 \tag{13}
$

Equation (9) verifies the distinction. The temporal multiplier on a balanced flux uses $b_0=1$ at every vertex regardless of $p$. A spatial transition to the neighboring balanced flux needs four separate odd harmonics. For $N=9$ the bare temporal electric ratio is **3.999692 in every row**.

| Independent chance of a half-turn | Magnetic coefficient retained | Direct square gap at nine pairs | Limiting gap |
|---:|---:|---:|---:|
| 0 | 100% | 1.820548 | 1.819842 |
| 0.10 | 40.96% | 1.476012 | 1.475805 |
| 0.25 | 6.25% | 1.380391 | 1.380284 |
| 0.50 | 0% | 1.377906 | 1.377800 |

A fair flip makes every odd coefficient zero. At a different step $x'=2g^2 b_2^4=2g^2(4/13)^{8N}$, with the temporal ring tuned to $x'$, the first surviving magnetic term is $(1-\cos 2\Theta)/g^2$ per square. To see this, take $b_2$ as the new small parameter. All higher even coefficients have total $o(b_2)$ by the tail estimate in §2, using the exact $|c_4|=5/208$ separately and $j\ge3$ for the rest. The same four-cycle argument works at leading order and the thermal remainder is still $o(x')$. This calculation does not assert the six-cycle correction at that new scale.

The physical single-square matrix now connects $n$ to $n\pm2$ with off-diagonal $-1/(2g^2)$ and retains the original diagonal. Even and odd flux sectors are separate. Its limiting gap is **0.792985**. A test at $N=2,\ x'=8.8931\,10^{-9}$ gives **0.792654** using all 64 ring sites. With odd coefficients zero, a nonvanishing state of (9) has the same parity on all four edges. The parity split agreed with the unsplit box at cutoff six within $1.3\,10^{-7}$, and split cutoffs ten and twelve agreed within $7.5\,10^{-8}$.

This is a second place the lost half-turn matters. The [earlier charge-two test](SHAPE_PLANE_MAXWELL.md) altered temporal winding and could penalize odd electric flux directly. Here the isolated electric ratio passes in all four cases. The gap around a physical square detects the change.

## 6 · What has been checked

Run from the project root with normal assertions enabled.

```sh
python3 -B -W error scripts/collective_shape_motion.py
```

* The real two-dimensional Gaussian overlap, rephased to the disk frame, was tested at 1,161 bend-displacement pairs. The largest edge phase change was $4.1\,10^{-15}$ or less. The product of scalar overlaps agreed with (2) within $5.1\,10^{-16}$.
* On 36 rings of 4, 8, 12 and 20 sites the laboratory position and momentum Hessians gave frequencies within $1.1\,10^{-13}$ of the twist prediction. The real-coordinate check uses both quadratic forms before diagonalizing. The long-ring calculation then uses the analytic spectrum.
* The first 257 bend modes from 16,384 samples agreed with the coefficient formulas within $7\,10^{-15}$. The program also compares the two binomial expressions with exact integers. The four-link calculation used up to 1,048,576 angular samples and 288 thermal sites. Results and grid sizes are in the [data file](data/collective_shape_motion.json).
* A separate one-handed, one-quantum diagnostic uses an arclength finite difference at 16, 32 and 64 interior points. It compares exact phase motion with holding the phases fixed at the midpoint **on the same scalar background**. At 64 points and zero external twist the operator discrepancy is below $2\,10^{-15}$ for reciprocal motion and about 0.00509 for $\eta=0.08$. The corresponding log heat-trace shift is $5.79\,10^{-6}$ in the latter case. This small sector checks the coupling mechanism. Inequality (12) uses all occupations.
* The [earlier film](CLOCK_FILM_UNIFIEDTHEORY.md) is unchanged. Its quaternion tests are separate controls. They supply no verification of (3), the lattice limit or the mobility estimates.

### Lean boundary

The following 48 declarations compile with Lean 4.28.0 and warnings as errors. The associated scripts print their axiom dependencies. Only the standard Lean axioms appear.

| Module | Checks | Scope |
|---|---|---|
| [CollectiveRadii](UnifiedTheory/Audit/CollectiveRadii.lean) | [11](scripts/CheckCollectiveRadii.lean) | Radial determinants, reciprocal products, phase injectivity, odd closure and scalar factorization |
| [CollectiveBends](UnifiedTheory/Audit/CollectiveBends.lean) | [11](scripts/CheckCollectiveBends.lean) | Coefficient polynomials, constants, moment step, bias powers, time limit and matched rate |
| [CollectiveSquares](UnifiedTheory/Audit/CollectiveSquares.lean) | [16](scripts/CheckCollectiveSquares.lean) | Local flux balance, square and rectangle powers, scalar time bounds and half-turn selection |
| [CollectiveResponse](UnifiedTheory/Audit/CollectiveResponse.lean) | [10](scripts/CheckCollectiveResponse.lean) | Detuning identities, cubic coefficient arithmetic, gap correction and arc bound |

These are component proofs. The model, connection, analytic Fourier argument, thermal traces, graph expansion, spectral limits and defect theorem are written mathematics. The numerical results use finite grids and flux boxes. No independent proof of a four-dimensional topology conjecture or inference from an AI release is used.

## 7 · What this buys UnifiedTheory

One mechanism now explains how a geometry coordinate can move at the clock rate without paying the independent-marker curvature penalty. The absolute electric scale survives because transport separates at each edge. A second part of the same cell, its scalar overlap, leaves a measurable magnetic energy after four link preferences close into a circulation. The time-spanning oscillators, frame-following derivative, pinned graph, integration law and relation (5) are all supplied. In particular the calculation does not determine $g$.

The next physical question is why the reciprocal constraint would persist. A candidate microscopic interaction should predict the width and restoring rate of departures in the adjacent radius product, with the arclength inertia and bend law computed in the same units. The fixed-defect theorem makes that test quantitative. A dynamical confinement calculation must also control any induced scalar or connection terms. Deriving such a constraint, taking a spatial continuum limit, producing gravity and identifying an empirical electromagnetic coupling remain open.
