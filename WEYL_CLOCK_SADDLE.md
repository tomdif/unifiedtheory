# What a microscopic Weyl clock would have to lose at a saddle

18 December 2026 · UnifiedTheory working note · [Detector](PACKET_WEYL_TILTED_CLOCK.md) · [Previous gravitational test](MORSE_NULL_ENERGY.md) · [Code](scripts/weyl_clock_saddle.py) · [Data](data/weyl_clock_saddle.json) · [Lean](UnifiedTheory/Audit/WeylClockSaddle.lean)

**Main deduction.** A first-order positive fermion clock cannot keep a continuous, nonzero response matrix at a Morse critical point. Suppose its calibrated current has a smooth leading Taylor term which remains invertible in all angular directions. Even allowing unequal speeds, cross terms and a limiting clock gradient that becomes null, the corresponding metric cannot agree with the incoming round Einstein-scalar solution at a saddle. This removes the special Morse metric ansatz from the previous gravitational exclusion, under different regularity and calibration assumptions.

**Main limitation.** The microscopic detector measures propagation in a supplied frame. Normalization loses a scalar factor. It does not establish a smooth continuation, the needed volume law or coupled Einstein evolution. An explicit family with the same axial spectral weights loses a direction. A second family has identical normalized cones and a different volume law. The radial calculation in §6.1 independently excludes the collapsing example for the static incoming data, even with arbitrary conformal rescaling.

The geometric proof in §§3–5 and §6.1 is proposed for review. The supporting algebra, the actual lattice probe tests and the sampling calculation have narrower verification scopes in §9. The word *Weyl* refers to a two-component fermion for the detector and to the trace-free curvature tensor for the gravitational test. They are different objects.

## 1 · Where the project supplies physics

The [event-bit clock](LOCAL_CAUSAL_CLOCK.md) gives a positive constraint and local readout for a supplied causal circuit. Its legal-sector constraint is unitarily equivalent to a weighted ideal-graph Laplacian tensored with the work identity. Path consistency alone does not specify a spacetime cone. The [two-component lattice detector](PACKET_WEYL_TILTED_CLOCK.md) supplies a more specific observable. In a regular laboratory patch it uses

$$
 D_a(p)=\boldsymbol\sigma\cdot E\sin(p)/a,\qquad
 B(1,-b)=I-\boldsymbol\sigma\cdot E b .
$$

For a coherently sampled wave packet on a tilted graph, the sum of addition and removal weights tends to $C=B^{-1}$ under the assumptions in the detector note. This uses a regular Cauchy graph and the specified order of limits. A single-site anticommutator is always the identity. See also [Cauchy-surface Dirac evolution](https://arxiv.org/abs/1404.1401). Section 6 uses the existing lattice calculation at **finite** spacing.

For comparison across patches, suppose a smooth chart and an absolute spinor normalization are available on a punctured ball. Model the Hermitian current as a real-linear map on covectors,

$$
 B_x(\xi)=(M_x\xi)_0 I+\sum_{j=1}^3(M_x\xi)_j \sigma_j,\qquad
 \eta=\operatorname{diag}(-1,1,1,1).
$$

At regular points $M_x$ is invertible. The [determinant of the principal symbol](https://discovery.ucl.ac.uk/id/eprint/1560979/1/YLFthesis.pdf#page=22) gives $-\det B_x(\xi)=\xi^T M_x^T\eta M_x \xi$. This is the cone quadratic form. The relation between fermion propagation and an effective tetrad has other [condensed-matter realizations](https://arxiv.org/abs/1702.04624).

A clock function $f$ supplies positive flux if

$$
 B_x(df_x)>0\quad\Longleftrightarrow\quad
 (M_xdf_x)_0>|(M_xdf_x)_{\rm spatial}|.
 \tag{1}
$$

The positivity here concerns the two eigenvalues of the flux matrix. It is independent of any null energy condition. In a single fixed laboratory frame the trace of $B(dt)$ is 2. Such a laboratory chart cannot meet (1) around a critical point while extending its coefficients there. A cover by moving laboratories needs a rule for identifying their frames and field normalizations.

## 2 · A result requiring no gravitational equation

Set the critical point at zero and write $df_x=Hx+O(|x|^2)$ for an invertible symmetric Hessian $H$. Its index $j$ counts negative eigenvalues.

### All four coefficients must vanish

If $M$ is continuous at zero, use $x=\pm r v$ in (1) and divide by $r>0$. In the limit, both $M_0 H v$ and its negative lie in the closed future Pauli cone. The only such vector is zero. Surjectivity of $H$ gives

$$
                       \boxed{M_0=0.}
$$

The vanishing argument also applies to matrix-valued positive fluxes with more spin components by pointedness of the positive semidefinite cone. It covers extrema as well as saddles. A smooth invertible change of spinor basis preserves the conclusion. Singular field renormalizations need not. This is a statement about a coefficient in a regular chart, not a claim that measured particle energies must all vanish.

### The time direction cannot avoid turning

Take the unpolarized current vector $T=M_x^T e_0$ and normalize it in the smooth Euclidean chart to $n=T/|T|$. Equation (1) gives $df(T)>0$. On each small sphere the straight-line interpolation from $T$ to the Euclidean gradient remains nonzero. The gradient can then be deformed to $Hx$ on that sphere. Thus

$$
 \deg(n|_{S_r^3})=\operatorname{sign}\det H=(-1)^j .
$$

This is the [index of a nondegenerate zero](https://web.math.ucsb.edu/~bigelow/books/MilnorDiff.pdf#page=21), related to the older [light-cone kink number](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.69.1719). Even for a singularly scaled current with no limiting $M_0$, the direction cannot extend continuously as a nonvanishing vector. The signed indices can cancel between different points. The separate absolute costs below cannot cancel on disjoint shells.

For a $C^1$ direction field define its diagnostic in the smooth chart by integrating the fourth power of the Frobenius norm of its derivative. On the unit angular sphere the three singular values give $|D_\omega n|^3\ge 3^{3/2}|\operatorname{Jac}_\omega n|$. Integrate using the degree and apply Hölder. The area is $2\pi^2$. Dropping the radial derivative gives

$$
 \int_{\epsilon<|x|<R}\!\!|Dn|^4\,d^4x
 \ \ge\ 18\pi^2\log(R/\epsilon).
 \tag{2}
$$

The constant is attained by $n=Hx/|x|$ with $H$ an orthogonal reflection or orthogonal involution. The log divergence persists in any smooth auxiliary chart with its own normalized directions. This is a diagnostic of the direction field, with no newly postulated action or probability weight.

For the family in [OpenAI's handle theorem, item 2](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/build/X-head.tex#L32-L49), capping the two collars gives $n_1\ge n_0+1$, $n_3\ge n_4+1$ and $n_2\ge2$ for interior counts as in [§6 of the previous calculation](MORSE_NULL_ENERGY.md). A positive two-component current then has at least four distinct critical neighborhoods with total slope at least $72\pi^2$ for (2). This coefficient cannot be added to the Weyl-curvature coefficient. The two integrals have different definitions. A standard history with the same inserted handles incurs the same local bound. A standard cylinder also permits a regular clock.

## 3 · From a current matrix to the metric

The normalized probe on a regular slice with positive conormal $\nu$ has principal matrices $B(\nu)^{-1/2} B(\xi) B(\nu)^{-1/2}$. Multiplying **all** of $B_x$ by any positive scalar function $s(x)$ leaves these normalized matrices unchanged. This concerns the cone and frozen normalized response. Derivatives of a field redefinition can affect lower-order terms. Absolute unnormalized weights and calibrated event volumes contain additional information.

Let $\mathcal V(x)$ denote the physical four-volume density in the smooth chart. The unique representative of the measured cone with that density is

$$
 g=\mathcal V^{1/2}|\det M|^{1/2} M^{-1}\eta M^{-T}.
 \tag{3}
$$

Its determinant is $-\mathcal V^2$. A convenient **additional** physical calibration is to interpret the raw current as a densitized tetrad, $M=\sqrt{|\det g|}\,e$, with $e^T\eta e=g^{-1}$. Then $|\det M|=\mathcal V^3$ and

$$
 g=|\det M|^{2/3} M^{-1}\eta M^{-T},\qquad
 M\longmapsto s M\quad\Rightarrow\quad g\longmapsto s^{2/3}g.
 \tag{4}
$$

The detector alone does not impose (4). Equation (3) also permits a separately measured smooth or power-law density.

### A sufficient microscopic regularity test

Suppose $M$ extends smoothly in the reference chart. Its first nonzero Taylor term is a matrix-valued homogeneous polynomial $M_\ell$ of degree $\ell\ge1$. Consider the condition

$$
             \det M_\ell(v)\ne0\quad\text{for every }v\ne0 .\tag{5}
$$

This allows arbitrary anisotropy. By (1), $M_\ell(x)Hx$ belongs to the closed future cone. It is nonzero under (5), even if it becomes null. If $\ell$ is even the two opposite rays give opposite limiting fluxes, in contradiction with (5).

**A stronger test at first order.** If $DM(0)\ne0$ and the ratio $\sigma_{\max}(M_x)/\sigma_{\min}(M_x)$ stays bounded on the puncture, then (5) is automatic. Write $L(v)=DM(0)[v]$. Wherever $L(v)\ne0$, the ratio bound forces it to be invertible. If $L(v)=0$ for some $v\ne0$, choose $w$ with $L(w)\ne0$. At directions $v\pm t w$ the leading flux divided by $t>0$ is $\pm L(w)H(v\pm tw)$. Passing to zero gives $L(w)Hv=0$ by pointedness, impossible.

In fact, if (5) fails at first order while $DM(0)\ne0$, some direction has $L(v)$ **nonzero and singular** by the same argument. Along that ray $\sigma_{\max}(M_{rv})\ge c r$ and $\sigma_{\min}(M_{rv})\le D r^2$ by Taylor expansion on a kernel vector. The condition number therefore grows at least as $c/(Dr)$. If $DM(0)=0$ but a bounded condition number is maintained, a nonzero quadratic leading term is impossible even on a single direction by the parity argument. The response must then be $O(r^3)$ or smaller. At higher odd order a common angular zero may survive a bounded condition number.

### What the scaling limit actually says

Use (5) and (3). Assume $r^{-\beta}\mathcal V(rx)\to V(x)>0$ in $C^3$ on compact annuli, with $V$ homogeneous of degree $\beta$, even and real analytic off zero. Take $\beta>-4$ for locally finite volume with this nonzero leading density. For the densitized calibration (4) these assumptions follow from (5) with $\beta=4\ell/3$. Put $p=1+\beta/4>0$, $\delta_r(x)=rx$. Then

$$
 g_r=r^{-2p}\delta_r^*g\ \longrightarrow\
 G=V^{1/2}|\det M_\ell|^{1/2} M_\ell^{-1}\eta M_\ell^{-T}.
 \tag{6}
$$

The determinant powers in (3) cancel the overall magnitude of $M$ at each regular point. Smooth Taylor convergence suffices for $C^3$ convergence in (6). $G$ is a nondegenerate, real analytic Lorentz metric on $\mathbb R^4\setminus\{0\}$ with $\delta_r^*G=r^{2p}G$ and antipodal isometry $x\mapsto-x$. The quadratic clock $F=x^THx/2$ has everywhere nonzero causal differential there. Its time orientation is fixed by choosing $dF(Y)>0$ for future timelike $Y$. These are all the tangent hypotheses needed next.

## 4 · Why the static incoming solution cannot reach this limit

**Conditional exclusion.** Assume the tangent properties in (6) and a Morse saddle, so $F$ takes both signs. No open incoming angular sector with an interval of radii down to zero can be locally isometric to the unit Einstein static universe throughout. This statement uses the higher symmetry of the approaching solution. It does not follow merely from absence of negative null energy.

**Step A · Pass local identities to the entire tangent.** On a static patch the curvature satisfies

$$
 W_g=0,\qquad \nabla\operatorname{Ric}_g=0,\qquad
 R_g=6,\qquad \operatorname{Ric}_g-2g=2\,dt\otimes dt .
$$

On the scaled patch replace 6 by $6r^{2p}$ and the subtracted metric by $2r^{2p}g_r$. For the last identity the form on the right is the pullback of $dt$. In particular that tensor has rank one and is positive semidefinite as a bilinear form. Passing to the limit gives

$$
 W_G=0,\qquad \nabla\operatorname{Ric}_G=0,\qquad
 R_G=0,\qquad \operatorname{rank}\operatorname{Ric}_G\le1 .
 \tag{7}
$$

The first three identities and the $2\times2$ minors are real analytic, hence hold on the whole connected punctured space by analytic continuation **of the limiting tensor only**. The original metric need not be analytic. Parallel transport then preserves the semidefinite sign and rank. It would be unsafe to conclude flatness just from small scalar curvature. A large boost could leave nonzero null Ricci curvature.

**Step B · A lemma about time functions on a homogeneous saddle.** Write $D_s(x)=e^s x$. There is no nonzero everywhere causal covector field $\theta=dU$ on the puncture, nowhere vanishing, for which

$$
                         D_s^*\theta=e^{q s}\theta,\qquad q\le0 .
 \tag{8}
$$

Here and below a null covector is allowed. To prove the lemma choose a smooth future timelike vector field $Y$ homogeneous of component degree one. Choose a future timelike field on the compact unit sphere, extend radially and use the time orientation defined by $F$. Then $|Y(x)|\le C|x|$ and $dF(Y)\ge m|x|^2$ for some $m>0$. The flow exists for all finite positive and negative times, since $|\partial_t\log |x(t)||\le C$. Also $|F|\le A|x|^2$. Starting at $F>0$ it goes to infinite radius in the future by exponential growth of $F$. Starting at $F<0$ it goes to infinite radius in the past by the reversed inequality for $-F$.

Reverse the sign of $\theta$ if needed so that $dU(Y)>0$ everywhere. There are two possibilities.

* If $q<0$, add a constant to $U$ so that $U(e^s x)=e^{qs}U(x)$. Indeed the difference is a constant on the puncture for each $s$. Commuting two dilations gives a common removable constant. Then $U$ tends uniformly to zero at infinite radius. Strict increase along $Y$ forces $U<0$ on $F>0$ and $U>0$ on $F<0$. Hence $U=0$ on $F=0$. The future flow through such a nonzero point has $F>0$ and $U>0$ immediately afterwards, a contradiction.
* If $q=0$, $U(r\omega)=k\log r+h(\omega)$ by the additive group law, with $h$ bounded on the unit sphere. The future and past routes to infinite radius force $k\ge0$ and $k\le0$, respectively. At $k=0$ an angular maximum gives $dU=0$, again impossible.

This proof needs a timelike test field, not strict timelikeness of either differential. It applies to the null limit of (1).

**Step C · Exclude the rank-one alternative.** If $\operatorname{Ric}_G$ is nonzero, (7) gives $\operatorname{Ric}_G=\theta\otimes\theta$ for a nowhere-zero null one-form. There is a global smooth square root oriented by $\theta(Y)>0$, obtained by contracting Ricci with $Y$ and dividing by $\sqrt{\operatorname{Ric}(Y,Y)}$. The square is parallel, hence so is $\theta$. A parallel one-form is closed, and the punctured four-space is simply connected, so $\theta$ is exact. Every constant homothety preserves covariant Ricci, hence $D_s^*\theta=\theta$ by the sign choice. This is (8) with $q=0$. Thus Ricci vanishes. Together with $W_G=0$ this gives full flatness by the [Riemann decomposition](https://assets.cambridge.org/97805215/14071/excerpt/9780521514071_excerpt.pdf#page=5).

**Step D · Exclude flatness without assuming a complete metric.** A flat torsion-free connection on simply connected punctured four-space has a global parallel orthonormal coframe. Integrating its closed entries gives a [developing map](https://www.math.umd.edu/~wmg/historical.pdf#page=10) $D$ into Minkowski space. It is a local isometry. At this stage injectivity and completeness have not been assumed.

The dilations act on the four-dimensional vector space of parallel one-forms by a linear group $P_s$. Its Lorentz inner product obeys $\langle P_s\alpha,P_s\gamma\rangle=e^{2ps}\langle\alpha,\gamma\rangle$. Every eigenvalue of the infinitesimal generator has **positive real part**. Otherwise take a complex eigenform $z$ of weight $\lambda$ with $\Re\lambda\le0<p$. Complex bilinear extension and the scaling identity imply both $\langle z,z\rangle=0$ and $\langle z,\bar z\rangle=0$. The real and imaginary parts span a totally null real subspace. In Lorentz index one this has dimension at most one, by equality in spatial Cauchy-Schwarz. Thus there is a real null eigenform of real weight $q\le0$. It is parallel, exact and forbidden by Step B.

The primitive $D$ therefore obeys $D(D_s x)=\exp(sA)D(x)+b_s$ where $A$ has the same expanding spectrum, up to transposition. Differentiating the group in $s$ gives an affine vector field $z\mapsto Az+b$. Since $A$ is invertible, translate the origin to its unique zero. Now

$$
             D(e^s x)=e^{sA}D(x),\qquad dD_x(x)=A D(x).
$$

The second identity implies $D$ never hits zero. On the compact unit sphere the norm of $D$ has a positive minimum and finite maximum. Since $\|\exp(-sA)\|\to0$ as $s\to+\infty$, $D(x)$ tends uniformly to zero at the puncture and escapes uniformly to infinity at large radius. Hence $D$ is proper as a map between punctured spaces.

A proper local diffeomorphism has open and closed image here and is a covering. Each fiber is compact discrete and finite, and properness keeps any additional sheets out of a small common neighborhood of a fiber. The target $\mathbb R^4\setminus\{0\}$ is simply connected. Consequently $D$ is a diffeomorphism onto punctured Minkowski space.

Finally the antipodal isometry preserves time orientation because $F(-x)=F(x)$. Conjugating by $D$ gives a time-orientation-preserving isometric involution of punctured Minkowski space. Such an isometry is affine since the flat connection is preserved, and fixes the omitted origin in its affine extension. Let $J$ denote its linear part. For any future timelike vector $v$, the vector $v+Jv$ is future timelike and fixed. But $x\mapsto-x$ has no fixed point on the puncture. This contradiction finishes the proof.

## 5 · What this changes for the four-spheres

The [project's gravitational equation](GRAVITY_FROM_CLOCK_CONSTRAINTS.md), specialized to one free scalar and $16\pi G=1$, gives $\operatorname{Ric}=\Lambda g+\tfrac12 d\chi\otimes d\chi$. The original unit round product collar forces $\Lambda=2$ and $\chi=\pm2t+\text{constant}$. The full regular product solves these equations. By [Cauchy uniqueness for Einstein and a scalar field](https://people.kth.se/~hansr/mghd.pdf) its incoming regular development is static up to the first obstruction.

The compact-strip argument in [the preceding note, §7](MORSE_NULL_ENERGY.md) applies unchanged. The regular flow of the clock from the incoming collar fills a component until it encounters its first incident critical level. A minimum cannot be approached from below. A maximum would close off the entire connected incoming component with no outgoing boundary. An incident saddle contains an open set of incoming directions where $F<0$. Step A applies there, and §4 excludes it. This reasoning uses no evolution law through the tip. It is specific to these data. The expanding and recollapsing zero-$\Lambda$ solution from the previous note does not automatically satisfy the parallel-Ricci hypothesis.

Thus, for the marked histories forced to have a saddle, at least one assumption must fail. A useful quantitative version takes a smooth densitized current with $DM(0)\ne0$. If the incoming collar and field equations hold up to the saddle, some angular direction must have condition number at least a constant times $1/r$. If instead the current remains well conditioned in a smooth bounded frame, the response must start at cubic order or smaller in magnitude and have an angular zero in its first nonzero homogeneous term, or vanish to all orders. This is necessary only. No existence of an evading gravitational solution is implied.

The result does not prove every microscopic origin must be Morse. It replaces one chosen cone shape by a test for any nondegenerate, even, analytic, homogeneous tangent with positive homothety exponent. A singular leading matrix can fail this particular test and still be excluded by a different normalization via (3).

## 6 · Can the actual finite detector see a collapsing direction?

Use the [existing tilted-slice routine](scripts/tensor_weyl_tilted_clock.py) with three experiments. For column $j$ choose physical wave vector $k e_j$, tilt $b e_j$, $b>0$, and positive dimensionless phase $x=ak$. Write $v=E e_j$, $u=b|v|$, and assume $b\|E\|_2\le 1-\delta$ for $0<\delta<1$. The sine model is tested locally with a frozen frame. These experiments require rods and spin channels in a common basis.

The lattice roots satisfy $p_\pm=x\pm u\sin p_\pm$. For $0<x/\delta<\pi/2$, contraction gives $0<p_\pm\le x/\delta$. The projectors onto $\pm v/|v|$ give the two contributions to the measured $2\times2$ matrix $C$. Their inverse weights are $1-u\cos p_+$ and $1+u\cos p_-$. No continuum extrapolation is needed.

Let $J=C^{-1}$. The measured column

$$
 \widehat v_i=-\frac{\operatorname{tr}(J\sigma_i)}{2b}
 =v_i\,\frac{\cos p_++\cos p_-}{2}
$$

has the exact direction. Assembling the three columns gives $\widehat E=E D$ for a diagonal $D$ with entries in $[d,1]$, $d=\cos(x/\delta)>0$. Hence

$$
 d^2 EE^T\preceq\widehat E\widehat E^T\preceq EE^T ,
 \qquad d\,\sigma_i(E)\le\sigma_i(\widehat E)\le\sigma_i(E).
$$

The finite-spacing bias is multiplicative even for a near-singular $E$. For exact correction let $\alpha=1-\lambda_{\max}(C)^{-1}=u\cos p_+(u)$. Differentiating the root equation yields

$$
 \frac{d\alpha}{du}=\frac{\cos p_+-u}{1-u\cos p_+}\ge\delta/2
 \qquad\text{if }d\ge1-\delta/2 .
$$

A scalar root solve on $[0,1-\delta]$ now recovers $|v|$. The direction comes from $J$. This inversion uses the specific native sine dispersion. It does not promise relative precision at arbitrary additive noise. For example a per-column error $\le e$ can perturb a singular value by $\sqrt3\,e$. A loss below that resolution cannot be certified this way.

### An exact blind spot and a diagonal control

Let $H$ be an orthogonal symmetric involution of mixed signature, $y=Hx$, $r=|x|$. Identify real four-vectors with quaternions and define $Q_y\xi=\bar y\xi$. Then $Q_y y=r^2e_0$, $Q_y^T Q_y=r^2 I$ and $\det Q_y=r^4$. The [symbolic test](scripts/weyl_clock_saddle.py) also verifies that $\operatorname{diag}(1,c,c,c)Q_y$ generates the conformal class of the previous Morse metric with cone width $c$. This is one algebraic realization, not a deduction from the bare event-bit dynamics.

Compare three explicit currents for $0<r\le1$,

$$
 \begin{aligned}
 M_A&=Q_y,\\
 M_B&=\operatorname{diag}(1,E(r)) Q_y,\qquad
 E(r)=\begin{pmatrix}1&0&\cos(r^2)\\0&1&0\\0&0&\sin(r^2)\end{pmatrix},\\
 M_C&=r^2 Q_y .
 \end{aligned}
$$

Each has positive clock flux. For A and B it is $r^2 I$ on $df=y$, while for C it is $r^4 I$. Use the moving orthogonal frame $Q_y/r$ and normalize by the time coefficient. A and C give the same entire normalized response. In B all three columns of $E$ have length one. Thus **all three currents have the same unpolarized axial spectra**, even at finite spacing under the chosen protocol. In B the first and third columns become parallel. Its condition number is $\cot(r^2/2)$.

A spin-insensitive measurement outside those axes suffices for this example. At lattice momentum $(x,0,-x)$ the positive band energy divided by $|\sin x|/a$ equals $|E(e_1-e_3)|=2\sin(r^2/2)$, versus $\sqrt2$ for the reference. Its ratio to the reference is also $\sigma_{\min}(E)$ here. For a general unknown frame, the three axial energies and the three pair-sum energies recover $E^TE$ by polarization. A single fixed diagonal is not universal.

| Radius $r$ | Condition number of B | Diagonal energy divided by A | Axial eigenvalue discrepancy |
|---:|---:|---:|---:|
| 1/2 | 7.958 | 0.176317 | 0 |
| 1/4 | 31.990 | 0.044187 | 0 |
| 1/8 | 127.997 | 0.011048 | $1.1\times10^{-16}$ |
| 1/16 | 511.999 | 0.002762 | $2.2\times10^{-16}$ |
| 1/64 | 8,192.000 | 0.000173 | $2.2\times10^{-16}$ |

At phase $0.16$, tilt $0.30$ and certified margin $0.50$, the recovered Gram matrices for 32 additional rotated and rescaled examples had maximum absolute entry error $2.56\times10^{-15}$ or less. The tilt formula uses dimensionless local lattice parameters in separate frozen patches. It is not a simulation of a propagating quantum field through a changing singularity. Model B fails (5), but nothing in this calculation demonstrates that B satisfies the Einstein equations.

### 6.1 · Closing the radial loophole even when the leading matrix loses rank

The previous example warrants a stronger check. For the **index-one and index-three** quadratic clocks with equal absolute Hessian eigenvalues, the following argument rules out every positive spatial matrix depending only on radius in the indicated moving frame. The eigenvectors can rotate with radius. No bound on the condition number or assumption on the conformal scale is required. The argument does require the stated dependence on the radial variable and block form.

Take $H=\operatorname{diag}(-1,1,1,1)$ or its negative. A positive conformal multiple of

$
       Q_{Hx}^{T}\operatorname{diag}(-1,U(|x|^2))Q_{Hx}
 \tag{9}
$

includes the normalized current metrics above for $U=(E^TE)^{-1}$. Allow any $C^2$ positive definite $U(s)$ on $0<s<s_0$. Only the regular side enters. Suppose the Weyl tensor vanishes in an open angular patch at every sufficiently small radius, as the incoming static solution requires. At **fixed** $s$ every curvature component of (9) is real analytic in angle. Indeed the radial values $U,U',U''$ are just constants and the angular expressions are rational with nonzero denominators. Conformal factors can be dropped for this vanishing test. Thus the tensor for (9) must vanish at all angles for each such radius.

At one radius write $s=r^2$ and evaluate in coordinates $x=rz$ after dropping the overall constant scale. The representative is $Q_{Hz}^T\operatorname{diag}(-1,U(s|z|^2))Q_{Hz}$. A constant spatial rotation can diagonalize $U(s)$ by quaternion conjugation, which rotates the imaginary coordinates and commutes with $H$. Take $U(s)=\operatorname{diag}(a,b,c)$ and write $(d,e,f)$ for the diagonal of $sU'(s)$. No derivative is assumed diagonal. Use $W_{ijkl}[m]$ for the component in these fixed rescaled coordinates evaluated at $z=e_m$. At these axes the metric is diagonal, so all-distinct components of Weyl and Riemann agree. With the [curvature convention used previously](MORSE_NULL_ENERGY.md) direct differentiation gives

$
\begin{aligned}
 W_{0213}[1]&=-(ac+af-c^2-cd)/c,&
 W_{0213}[3]&=(a^2-ac+af-cd)/a,\\
 W_{0123}[2]&=(bc+bf-c^2-ce)/c,&
 W_{0123}[3]&=-(b^2-bc+bf-ce)/b .
\end{aligned}
$

In particular,

$
 \boxed{\begin{aligned}
  a W_{0213}[3]+c W_{0213}[1]&=(a-c)^2,\\
 -b W_{0123}[3]-c W_{0123}[2]&=(b-c)^2 .
 \end{aligned}}
$

These identities refer to a common representative on each sphere. A varying multiplier would change the relative component sizes, but preserves vanishing at every point. The [symbolic checker](scripts/weyl_clock_saddle.py) differentiates the two matrix factors $Q$ and the middle factor separately with all six independent off-diagonal entries of $sU'$ and $s^2 U''$ retained. At $e_m$ the latter factor has first derivative $2\delta_{im}sU'$ and second derivative $2\delta_{ij}sU'+4\delta_{im}\delta_{jm}s^2 U''$ on its spatial block.

Vanishing forces $U(s)=a(s)I$ on the entire interval. Put $d=s a'(s)$. At $z=e_1$ define signed sectional quantities $S_{ij}=R_{ijij}g^{ii}g^{jj}$ without summation. A conformally flat curvature tensor has $S_{01}+S_{23}-S_{02}-S_{13}=0$ because the trace terms cancel in complementary pairs. For this metric the difference is

$
         2(2a^2-ad+2a+d)/a^2 .
$

It follows that $(a-1)s a'=2a(a+1)$. For $F(a)=a+2+1/a$ this gives $s\,dF/ds=2F$ **without dividing by $a-1$**. Thus $F(a(s))/s^2$ is constant throughout the punctured interval. This is impossible because $F\ge4$ as $s\downarrow0$.

This eliminates the proposed direction collapse B as a conformally flat incoming geometry. It also covers arbitrary vanishing, divergent or oscillatory radial speeds in (9). It does not treat general angular dependence in the spatial matrix, a freely varying time-space shift or a first incident index-two point outside §4. A topological requirement of some odd-index saddle somewhere does not put that saddle first in the Cauchy development.

## 7 · A second observable fixes the missing scale in these examples

For the densitized calibration (4) the three densities with respect to the smooth chart measure are

| Model | Volume density | What differs |
|---|---|---|
| A | $r^{4/3}$ | Invertible linear response away from the origin |
| B | $r^{4/3}\sin(r^2)^{1/3}$ | A spatial direction collapses |
| C | $r^4$ | Same normalized cones as A, different absolute response |

In fact C reproduces the original Morse metric at $c=1$, while A differs by $r^{-4/3}$ in the metric. If event density can be calibrated independently, this supplies a test of the interpretation of the raw matrices.

Take 4,096 independent proper-volume events **inside** a known coordinate ball of radius $R=1/4$ centered on the critical point. The count is conditional on having this many local events. Measure $K$ inside the smaller radius $sR$, with $s=(8/9)^{3/2}\simeq0.83805$. This value maximizes the leading difference $s^{16/3}-s^6$ between A and B. The probabilities for A and C are exactly $(8/9)^8$ and $(8/9)^{12}$. For B the density is $r^2[\sin(r^2)/r^2]^{1/3}$. Its bracket before the cube root lies between $L=1-R^4/6$ and 1, hence

$$
             L^{1/3}s^6\le p_B\le L^{-1/3}s^6 .
$$

This is inside $[0.3463,0.3466]$ by rational cubing.

| Observation | Decision for these three models | Upper bound on wrong decision given that model |
|---|---|---:|
| $K\ge1507$ | A | 0.197% |
| $1207\le K<1507$ | B | 0.226% |
| $K<1207$ | C | $4.05\times10^{-14}$ in probability |

The program evaluates the conservative binomial tails by integer recurrence and checks that all three errors are below $1/400$. It uses $p_A\ge0.3897$, $p_C\le0.2434$ and the two rounded endpoints for B. There is no fitting to a simulation. The requirement of a known center and radius is essential. The test is not order-only and its error rates do not extend to free volume weights, unknown frames, correlated histories or other geometries. Reaching 4,096 local samples can require far more global events.

## 8 · A cost for a finite local implementation

Suppose an unamplified coherent detector uses $m$ canonical sites. For each site the two spin rows at its sampled time form a contraction into the common one-particle space. For normalized packet coefficients $a_j$, the triangle and Cauchy-Schwarz inequalities give $\|\sum a_j W_j\|^2\le(\sum |a_j|)^2\le m$. Equivalently, the measured packet anticommutator has largest eigenvalue at most $m$. This estimate even allows different sampling times. Equality is kinematically possible for identical row maps. The script checks both aligned maps and randomly chosen isometries.

Assume, in addition, that on a unit chart conormal a raw positive flux obeys $\|B(\nu)\|\le Lr$ and the target is its unnormalized inverse in that same surface measure. Reproducing the largest weight to relative error $\epsilon<1$ requires $m\ge(1-\epsilon)/(Lr)$. If the patch fits at most $D(r/a)^3$ sites at spacing $a$, then

$$
                 r\ge \left(\frac{1-\epsilon}{DL}\right)^{1/4}a^{3/4}.
$$

For a bound $Lr^\ell$ the exponent of $a$ is $3/(3+\ell)$. This is a necessary sampling condition under the indicated raw calibration. No instrument-independent minimum length is inferred. An explicitly amplified readout or a canonical field rescaling changes the comparison.

## 9 · What was verified and what could break it

* [The Lean module](UnifiedTheory/Audit/WeylClockSaddle.lean) checks 26 supporting results. They include the positive-cone limit, vanishing given the directional limits, two-sided and parity tests on the leading matrices, the null-plane identity, the sign crossing and logarithmic drift arguments, finite probe inequalities, sampling algebra, the index budget and the full one-dimensional contradiction for (9) given its curvature equation. [The axiom audit](scripts/CheckWeylClockSaddle.lean) uses the standard propositional extensionality, classical choice and quotient soundness axioms.
* [The Python calculation](scripts/weyl_clock_saddle.py) imports the original lattice probe, checks the quaternion identities symbolically, measures the blind spot, reconstructs skew frames, derives the two mixed-axis identities and isotropic curvature equation for (9), and verifies the rational probability bounds. A 48-tetrahedron cubical boundary recovers degrees $+1,-1,+1,-1,+1$ in order of Morse index for two specified direction maps and zero for a constant control. This tests a finite interpolation on those examples. Unknown fields require independent interpolation error bounds.
* The [earlier curvature routine](scripts/morse_null_energy.py) gives rescaled Weyl-square readings $11.99422569$ and $17.37202116$ along one incoming direction for the unit and a constant skew frame. Agreement across four radii tests homogeneity. This is a diagnostic, not a numerical proof of the general exclusion.
* The proof involving the developing map, the analytic continuation of the limiting curvature identities, the degree integral, the continuum detector interpretation and the topology input remain outside Lean. They should be checked independently.

The next physical issue is whether independently measured packet weights and event counts satisfy (3) with a well-behaved leading density and a common field normalization. A singular rescaling can change (4) while keeping all normalized local propagation data fixed. A genuinely emergent model needs to predict that calibration and the dynamics that maintain it. The three supplied controls make both failures testable without claiming an exotic manifold has been observed.
