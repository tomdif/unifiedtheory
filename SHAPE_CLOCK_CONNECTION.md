# A gauge phase from the oscillators that measure shape

18 December 2026 · UnifiedTheory working note · [Run the calculation](scripts/shape_clock_connection.py) · [Data](data/shape_clock_connection.json) · [Connection proofs](UnifiedTheory/Audit/ShapeClockConnection.lean) · [Readout proofs](UnifiedTheory/Audit/ShapeClockReadout.lean)

**Result.** In a fixed-area sector of the project's [two-shear model](TWO_FIBER_VACUUM_SHEAR.md), one oscillator excitation acquires a measurable rotation from changes of the very shapes that determine the matter metric. The connected response of the original geometry kernel gives exactly twice that angle on every edge. This realizes the film's button in two readouts of the same system. A finite quantum calculation uses a real geometry transfer, excites one of its existing oscillators and moves the excitation by swaps. It takes no link angles, electromagnetic potential or prescribed sequence of evolving shapes as input.

**Scope.** The result is conditional on the choice of marker, excitation and transport. The carrier dispersion, the real marker vacuum, the charged excitation and the detector are four different parts of the model. The real vacuum alone has zero phase. The geometry coordinates and base clock are still inputs to the model class. A continuum test identifies the resulting field with transport of transverse directions in a class of metrics. The derivation of those entire spacetimes from this quantum transfer remains open.

| Question | Outcome |
|---|---|
| Is there a source for the [previously supplied phase](CLOCK_FILM_UNIFIEDTHEORY.md)? | Yes, an oriented first excitation in the marker sector gives one. |
| Is the same angle visible to geometry? | The response of the log of the vacuum kernel rotates by twice the angle. |
| Does it survive motion of quantum geometry? | Yes. A nine-state geometry changes its motion when the excitation moves. Both a filtered exchange and its unitary part give a signed signal. |
| Could a finite list of shapes fake it? | A continuous-shape calculation at fixed spatial sites gives a nonzero limiting response of $1/4$ in specified time units. |
| Does it measure spacetime curvature? | In a block metric with two transverse symmetries it measures a component of the Levi-Civita curvature. An independent vacuum-wave example verifies convergence. |
| Is this enough for electromagnetism or a global clock? | No. A single shape pair forces $F\wedge F=0$. A frame connection can be set to zero at a point. A calibrated, everywhere nonzero time increment requires additional physics. |

## 1 · Where the complex number comes from

Write the measured transverse metric as $Q=A S$, where $A>0$ is area and $S$ is symmetric positive of determinant one. In the [existing model](TWO_FIBER_VACUUM_SHEAR.md), the dispersion uses $p^T Q^{-1}p$. At fixed area the shape coordinate has two real components. Write $s=(u,v)$ with $v>0$ and use

$$
 E_s=\frac1{\sqrt v}\begin{pmatrix}1&u\\0&v\end{pmatrix},\qquad
 S_s=E_s^T E_s,\qquad
 \psi_s(y)=\pi^{-1/2}\exp(-y^T S_s y/2).
$$

These are the existing real marker wavefunctions. The variables $u=Q_{\rm Gowdy}$ and $v=e^{-P_{\rm Gowdy}}$ give the target coordinates of the [two-polarization calculation](GOWDY_TWO_POLARIZATION_VERTEX.md). A unit change in the lab frame determines a change of variables in the oscillator. An independent choice $E_s\mapsto R_s E_s$ with $R_s\in SO(2)$ leaves the measured shape unchanged.

Use the sector with $b\ge3$ identical copies, no extra coherent occupation and fixed area. Its edge factor is $K_{ji}=h_{ji}^b$ with $h_{ji}=\langle\psi_j,\psi_i\rangle$. Every overlap is positive. Any unmodified vacuum loop has phase zero. This blocks the most direct identification of a gauge phase with the vacuum overlap.

### The additional probe choice

In one of those copies resolve the two normalized linear modes

$$
 \chi_s(y)=\sqrt2\,E_s y\,\psi_s(y).
$$

These are the first oscillator modes for the isotropic oscillator in the whitened coordinate $E_sy$. For example the local operator $(-\partial_y^T S_s^{-1}\partial_y+y^T S_s y)/2$ has just this ground state and doublet. The existing static covariance alone does not specify that local Hamiltonian or insist that we read out this sector. The projections can also be defined directly using the wavefunctions. For the general idea that transporting a degenerate subspace can produce a gauge connection see [Wilczek and Zee](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.52.2111).

For a hop from $i$ to $j$ let $D_{ji}$ have entries $\langle\chi_{j,\alpha},\chi_{i,\beta}\rangle$. Gaussian integration gives

$$
 h_{ji}=\frac{2}{\sqrt{\det(S_i+S_j)}},\qquad
 D_{ji}=2h_{ji}E_j(S_i+S_j)^{-1}E_i^T.
$$

With $M=E_jE_i^{-1}$, the second expression is $2h M(I+M^T M)^{-1}$. Its singular values coincide because those of $M$ are reciprocal. More explicitly, for $M=\left(\begin{smallmatrix}p&q\\r&s\end{smallmatrix}\right)$ of determinant one put $a=p+s$, $d=r-q$. Then $\det(I+M^T M)=a^2+d^2$, and

$$
 D_{ji}=h_{ji}^2 R(U_{ji}),\qquad
 U_{ji}=\frac{a+i d}{\sqrt{a^2+d^2}},\qquad
 R(z)=\begin{pmatrix}\Re z&-\Im z\\ \Im z&\Re z\end{pmatrix}.
$$

The two circular vectors $(1,\mp i)/\sqrt2$ pick conjugate eigenvalues. The positive convention picks $U$. Reversing the edge conjugates $U$. Rotating the two local bases multiplies it by $e^{i(\theta_j-\theta_i)}$. Only relative phases on a closed route are independent of these choices.

For $s_i=(u_i,v_i)$ and $s_j=(u_j,v_j)$ define $a_0=v_i+v_j$, $d_0=u_j-u_i$, $L=a_0^2+d_0^2$. In these coordinates the whole answer is

$$
 h=\frac{2\sqrt{v_i v_j}}{\sqrt L},\qquad
 \boxed{U=\frac{a_0-i d_0}{\sqrt L}},\qquad
 G=hU=\frac{2\sqrt{v_i v_j}}{a_0+i d_0}. \tag{1}
$$

The code calculates $D$ from the real covariance matrices. It uses (1) as a separate check. Cartesian Gauss-Hermite integration of the wavefunctions over 96 random pairs agreed to within $1.1\times10^{-15}$ in the recorded double-precision run. The earlier real carrier stiffness and independent transfer inertia also agreed at $0.00904296034446$ for the original reference settings. The stiffness check concerns the underlying scalar carrier. The calculations below isolate the marker sector.

## 2 · The same rotation is encoded in the energy response

Measure the connected mixed endpoint derivative of the **original real edge kernel**. For a pair of independent perturbations take rows at $j$, columns at $i$, in coordinate order $(u,v)$. Use the unit tangent frames $v\partial_u,v\partial_v$ of the hyperbolic metric $(du^2+dv^2)/v^2$. The normalized response is

$$
 C_{ji}=\frac4b v_j v_i\,\partial_{s_j}\partial_{s_i}\log K_{ji}
 =\frac{4v_i v_j}{L^2}
 \begin{pmatrix}a_0^2-d_0^2&2a_0d_0\\-2a_0d_0&a_0^2-d_0^2\end{pmatrix}
 =\boxed{h^2 R(U^2)}. \tag{2}
$$

Indeed the two separate $\log v$ terms make no contribution. Differentiating $-\frac12\log L$ gives the four entries. At coincidence $C=I$. With the energy $-\log K$, take the negative mixed energy derivative. The logarithm matters. The raw second derivative of $K$ includes an additional product of first derivatives.

The marker metric at coincidence is $b(du^2+dv^2)/(4v^2)$. Thus the two angles have independent definitions. One uses a traveling excitation. The other uses changes in the force on one endpoint when the other is moved. If one uses transverse axes to represent the two traceless shear components, rotating the axes once rotates that component frame twice. Equation (2) is exact even for a large change of shape. It concerns the specified power kernel. An extra coherent occupation, another interaction or a different choice of modes can change the derivative.

**A three-shape experiment.** Take $A=(0,1), B=(3/2,1), C=(0,2)$. This uses $A$ as a point name locally. The loop $A\to B\to C\to A$ has

$$
 W=\frac{4-3i}{5}\,\frac{2+i}{\sqrt5}=\frac{11-2i}{5\sqrt5},
 \qquad W^2=\frac{117-44i}{125}.
$$

The marker angle is $-10.30484647^\circ$. The mixed-response angle is $-20.60969294^\circ$. Independent numerical integration of the three doublets, differentiation of the real kernel and the exact expression agree. In contrast, choosing all shapes on one hyperbolic geodesic makes closed phases trivial. This also holds on a tilted semicircle, where individual edge phases can be nonzero.

**What transfers from the film.** Vary the shape around a loop and compare the two normalized readouts. The second is the first squared. This leaves a half-turn invisible to shear data alone. This is a relation between representations. It does not identify doubling with a forward time step or supply the independent settings needed for every use of the film's arithmetic theorem.

## 3 · A moving quantum geometry with no input link angles

### The transfer and its excitation

Use a three-site ring in the first spatial direction with $s_0=A$ fixed. Each of the other two sites takes values in $\{A,B,C\}$. The resulting geometry has nine basis vectors $|g\rangle$. The finite alphabet and unit time interval in this section are regulators. Use three copies per edge, the original scalar weight $h^3$ and a symmetric split of the spatial factors,

$$
 D(g)=\prod_{\text{spatial edges }ij}h(s_j,s_i)^3,\qquad
 T(g',g)=\sqrt{D(g')D(g)}\prod_{j=0}^2 h(s'_j,s_j)^3.
$$

$T$ is a real positive transfer matrix. Its smallest and largest eigenvalues here are $0.01559234$ and $3.02978621$. Put $\lambda=\lambda_{\max}(T)$, $H=-\log(T/\lambda)$. The commutator of $H$ with the shape coordinate $u_1$ has Frobenius norm $2.3410$. The shape genuinely moves.

For an excitation at site $x$ replace one temporal overlap $h$ there by its circular first-mode matrix element $h^2 U^\sigma$, $\sigma=\pm1$. Keep the same spatial energy. The two choices of hand give

$$
 T_x^\sigma(g',g)=T(g',g)h(s'_x,s_x)U(s'_x,s_x)^\sigma,\qquad
 H_x^\sigma=-\log(T_x^\sigma/\lambda).
$$

These entries are obtained from the oscillator matrix element before taking a logarithm. The ratio $G$ in (1) is itself a Gram kernel of the unit vectors $\sqrt{2v}\exp(-v s+i u s)$ on $s\ge0$. The Schur product preserves positivity. Its diagonal multiplier is one, so $0<T_x^\sigma\le\lambda I$ on the finite set. Indeed $T\ge cI$ gives the same lower bound for the Schur product. The two Hamiltonians are self-adjoint. The prescription of reading a transfer by its negative log and allowing the mobile mode to replace one copy on temporal edges is extra model structure.

### A hop with no phase instruction

Swap the designated oscillator registers at neighboring sites, then project onto one arriving excitation and the restored departing ground state. The first overlap supplies $h^2 U^\sigma$ and the returned vacuum supplies $h$. The success amplitude is **$h^3 U^\sigma$**. Failure goes into orthogonal register modes. The swap is independent of shape. A scalar exchange gives no such rotation.

The successful operation is a contraction. The audit reports it with its actual losses. It also tests the unitary polar part $U^\sigma$, the unique rotation of this nonsingular overlap, as a separate lossless detector convention. This convention needs additional control. Replacing the successful amplitude by a unit phase in data analysis without recording losses would bias the result.

Use the [project's ordered Weyl walk](GAUGE_WALK_COUPLING.md) on a $3^3$ torus. The shape depends on $x$ only. The $y,z$ coordinates are passive position labels. Each full step ends with $e^{-i\tau H_x^\sigma}$ at the destination $x$. The complete input is the nine-component geometry vector, the initial position, the spin preparation and the mode hand. The program propagates every path with the project's spin projectors. It also calculates the two selected paths independently.

### What the detector measures

At $(0,2,2)$ after two steps, the two routes first visit $x=+1$ and $x=-1$ respectively. Let $a,b$ now denote the **outgoing geometry vectors** on those two routes, excluding the spin factors. For normalized input $(c,d)$ the output spin-up vector is $[(c+d)a+(c-d)b]/8$. Write $p_+,p_-$ for the $+X,-X$ launch probabilities of reaching this site, $p_Z,p_Y$ for the $+Z,-Y$ launches. Count from the original ensemble, retaining losses. Then

$$
 32p_+=\|a\|^2,\quad 32p_-=\|b\|^2,\quad
 m=(p_++p_-)/2,\qquad
 \boxed{z=\frac{p_Z-m+i(p_Y-m)}{\sqrt{p_+p_-}}=
 \frac{\langle b,a\rangle}{\|a\|\|b\|}.} \tag{3}
$$

A zero denominator means the phase cannot be read. With unitary hops the first two probabilities are $1/32$ and this reduces to the [film calculation](CLOCK_FILM_UNIFIEDTHEORY.md). The other three ports $(0,\pm2,\pm2)$ agree after the known sign correction. A loss of visibility can now come from distinguishable geometry states.

For the unitary convention let $R_\pm$ transport the excitation from site zero to the indicated neighbor, diagonal in geometry, and put $K_\pm^\sigma=R_\pm^\dagger H_{\pm}^\sigma R_\pm$. The final common time step drops out. For initial geometry $\eta$,

$$
 z_\sigma(\tau)=\langle\eta,e^{i\tau K_-^\sigma}e^{-i\tau K_+^\sigma}\eta\rangle.
$$

A local rephasing is a diagonal basis change at each site and configuration. It conjugates the transfer and its logarithm there. Along each route intermediate basis changes cancel. Transforming the source state as well preserves (3). Both implementations passed 40 additional random geometry and basis comparisons with signal error below $6.6\times10^{-15}$.

### An analytic reason the phase cannot disappear from the generator

Pin the negative neighbor also to $A$ and leave the positive one free. The negative route now uses the real unexcited Hamiltonian. On the positive route the transfer in the source frame has the entry from $B$ to $C$ equal to its positive unexcited value times $h_{CB} W$. Its imaginary part is nonzero by §2. If the Hamiltonian in that frame were real, its exponential would be real. More quantitatively, for positive $K$,

$$
 \|\operatorname{Im}K\|_{\rm op}\ \ge\
 \|\operatorname{Im}(e^{-K})\|_{\rm op}.
$$

Here imaginary part is entrywise in the fixed real source basis. Apply the Duhamel formula to $K$ and its entrywise conjugate, use contractivity of both exponential factors and divide by two. With the same normalization as the nine-state experiment the lower bound was $0.01281$ and the measured left side $0.16844$. The log prescription cannot remove every signed effect. Some initial states will still be insensitive.

### Results, including the controls that lost the signal

Take $\eta=(|A,B,A\rangle+i|A,C,A\rangle)/\sqrt2$ in site order $0,+,-$. This is a deliberately moving, reflection-asymmetric input. No time history is specified. At $\tau=0.45$ the two orientations give the following results.

| Hopping rule | Hand | $p_Y$ | $\operatorname{Im}z$ | Visibility |
|---|---:|---:|---:|---:|
| Unit rotation | + | 0.029640 | −0.051523 | 0.995481 |
| Unit rotation | − | 0.033827 | +0.082476 | 0.995211 |
| Actual projected swap | + | 0.019276 | −0.029755 | 0.931145 |
| Actual projected swap | − | 0.021013 | +0.075718 | 0.932523 |

For the two $-Y$ swap runs the total success probabilities over all positions were 0.568525 and 0.566441. The difference at the specified detector persists with actual losses included. The two opposite-handed signals need not be conjugate, since the initial geometry is complex and both runs move forward in time.

The unitary signed response $[\operatorname{Im} z_--\operatorname{Im} z_+]/(2\tau)$ was $0.14888744$. Its zero-time derivative prediction is $0.14838030$, from the expectation of half the hand difference of $K_+-K_-$. For this state it equals the imaginary part of the forward off-diagonal entry in $K_+^{+}-K_-^{+}$. The symmetric finite difference at $\tau=0.0025$ gave $0.14838005$. Subtracting hands removes a real diagonal contribution that would contaminate a one-handed test.

* Reflecting all $u$ coordinates reversed the signed response. Using just the absolute overlaps gave zero. Both a vertical geodesic and a semicircle gave zero to roundoff. Setting $\tau=0$ gave $z=1$ for the unitary detector.
* In the reflection-even bare ground state the signal was real, $0.99861676$. The exact visibility identity $1-\Re z=\|a-b\|^2/2$ for unit outputs predicts $\| (K_+-K_-)\eta\|^2/2$ as the second-order coefficient. It gave $0.00743897$, compared to $0.00743895$ by evolution. A visibility deficit on its own cannot diagnose handed curvature.
* The mean shape coordinate $u_1$ after one interval was $0.420479$ under the bare Hamiltonian and $0.483554$ with the positive hand carried on the positive branch. Reversing the hand on that branch gave $0.474046$. The probe changes how the geometry evolves. The full change from the bare result includes the change in overlap magnitudes.

## 4 · Removing the finite shape list and the time step

This section gives a separate limiting family. The number of spatial sites stays fixed. The geometric degrees of freedom range over full hyperbolic planes. The time refinement **changes the number of temporal markers**. Keeping the original three temporal markers fixed while relabeling the duration would give a different limit. The operator argument below is a written proof.

### The continuum generator

Let $b=2B$ be the temporal copy count, $\delta=1/B$ the time step and $d\mu=du\,dv/v^2$ the invariant measure. Keep the spatial energy $V=-3\sum_{\rm spatial}\log h$ fixed. Pinned sites are omitted from integrations. The temporal transfer of one free shape in the unexcited sector has kernel $h^{2B}/c_B$ with

$$
 h=\operatorname{sech}(r/2),\qquad c_B=\int h^{2B}\,d\mu=\frac{4\pi}{B-1}.
$$

Here $r$ is hyperbolic distance. At the excited site multiply by $G$ or $\bar G$ from (1). Take the product over the moving sites and multiply on both sides by $e^{-\delta V/2}$. Call the operator $\mathcal T_B$. It is a positive self-adjoint contraction by the Gram representation and the unit scalar row integral. Relative to the unexcited kernel the excited row has absolute integral $(B-1)/(B-1/2)$. The common normalization keeps this small energy shift.

The infinitesimal connection in radians is
$$
 \mathcal A=-\frac{du}{2v},\qquad F=d\mathcal A=-\frac{du\wedge dv}{2v^2}. \tag{4}
$$
Indeed (1) has this linear term. More strongly, its phase is the integral of $\mathcal A$ along the hyperbolic geodesic between the endpoints, modulo $2\pi$. On a vertical line both are zero. On a semicircle $u=u_0+R\cos\theta,\ v=R\sin\theta$, the integral is half the change in $\theta$ and the endpoint formula agrees. The generator in the excited sector at site $j$ is

$$
 H_{j,\sigma}=V-\sum_{\ell\ne j}\Delta_\ell-\Delta_{j,\sigma}+\tfrac12,\qquad
 \Delta_\sigma=v^2\left[(\partial_u+i\sigma/(2v))^2+\partial_v^2\right]. \tag{5}
$$

The convention is $\nabla_\sigma=d-i\sigma\mathcal A$. Without an active excited site use the ordinary Laplacians and omit the constant.

**Local expansion.** In geodesic normal coordinates, parallel transport the value of a smooth test function from the integration point back to the center. The angular mean is $f+r^2\Delta_\sigma f/4+O(r^3)$ by the covariant Taylor formula. Set $y=\tanh^2(r/2)$. For the scalar kernel its radial probability is $(B-1)(1-y)^{B-2}dy$. Thus $\mathbb E r^2=4/B+O(B^{-2})$ and $\mathbb E r^3=O(B^{-3/2})$, by $r=2\operatorname{artanh}\sqrt y$ and the beta moments, with exponential suppression outside a fixed ball. Multiplying by $h$ changes the leading second moment only at order $B^{-2}$. The row factor gives $1-1/(2B)+O(B^{-2})$. The two endpoint factors yield $-V/B$. Therefore $B(I-\mathcal T_B)f\to H_{j,\sigma} f$ on smooth compactly supported functions in $L^2$. On a fixed enlargement of the support the expansion is uniform. Outside it the absolute kernel restricted to large displacements has exponentially small row and column integrals. The same estimate works for finitely many sites by a union bound.

**Passage to real time.** For integer copies at least three, the transfer has trivial null space. One way to see this uses the real oscillator Gram vectors before inserting $G$. For each site their product on $b$ samples has exponent $-\operatorname{tr}(S Y)/2$ with $Y=\sum y_k y_k^T$. The samples cover the positive two-by-two matrices with full support. The optional factor $\sqrt{2v} e^{-vs+i\sigma u s}$ is bounded and nonzero for fixed $s>0$. A null vector of the Gram operator has zero transform for almost every sample and almost every such $s$. To justify this for an $L^2$ coefficient, first cut it off in shape space and then take the limit in the bounded Gram map. On compact subsets of positive $Y$, the exponential dominates the invariant volume by Cauchy-Schwarz since $\operatorname{tr} S=2\cosh r$ relative to the identity. Thus the pointwise transform agrees almost everywhere with the limit and is continuous in $Y$. It vanishes on the open positive cone. Tilting by one strictly positive $Y$ gives a finite measure with exponential moments. Uniqueness of the multivariate Laplace transform forces it to vanish, and the nonzero endpoint and mode factors can be divided out. This works for a product of finitely many sites.

The manifold is complete, the connection smooth and $V$ smooth nonnegative. The limiting magnetic Schrödinger operator is essentially self-adjoint on that core by [Shubin's theorem](https://arxiv.org/abs/math/0007019). For $A_B=B(I-\mathcal T_B)$, convergence of $(1+A_B)^{-1}$ follows first on $(1+H)f$ for core vectors by the resolvent identity and the norm bound one, then by density. This gives strong convergence for continuous spectral functions vanishing at infinity by polynomial approximation in $(1+x)^{-1}$. For the actual log generator the spectral function of $A_B$ is $-B\log(1-x/B)$, tending to $x$ uniformly on compact energy intervals. The squared norm above energy $M$ on a core vector is bounded by $\langle f,A_B f\rangle/M$, uniformly for large $B$. A continuous cutoff and density now give strong convergence of the real-time unitaries at any fixed time, also for a fixed finite product with bounded hops. This argument does not interchange time differentiation and the limit.

### A prediction that requires a moving geometry

Pin the source at the disk origin using $z=(u+iv-i)/(u+iv+i)=\rho e^{i\theta}$, $\rho=\tanh(r/2)$. Transport out and back using the polar hop. This removes the radial gauge phase of (1). The remaining connection is $-(\cosh r-1)d\theta/2$, since it is regular at the origin, has curvature (4) and is in radial gauge. With $L=-i\partial_\theta$, the angular contribution to the Hamiltonian becomes

$$
 \frac{(L+\sigma(\cosh r-1)/2)^2}{\sinh^2r}
 =\frac{L^2}{\sinh^2r}+\frac{\sigma L}{1+\cosh r}
   +\frac14\tanh^2(r/2).
$$

The signed short-time response of the two-route detector is therefore
$$
 \lim_{\tau\to0}\frac{\Im z_-(\tau)-\Im z_+(\tau)}{2\tau}
 =\left\langle\frac{L_+}{1+\cosh r_+}-\frac{L_-}{1+\cosh r_-}\right\rangle. \tag{6}
$$
A pinned negative site contributes zero. Common potentials and the constant excitation energy drop out. For an initial wave proportional to $z(1-|z|^2)^{3/2}$ on the moving positive site, $L=1$ and $x=\rho^2$ has density $6x(1-x)$. This vector is in the generator domain, as can be checked by cutoff at large $r$ with exponential decay. Since $1/(1+\cosh r)=(1-x)/2$, the response is **$1/4$**. A radial state has zero signed response. Complex conjugation reverses it.

### An independent finite-kernel calculation with a bound

For one moving site between two pinned origins the potential is $V=-3\log(1-|z|^2)$. Use $f_B=z(1-|z|^2)^{p_B}$ with $p_B=3(1-1/B)/2$. The two spatial half-weights restore exponent $3/2$ inside the transfer. Put $n_B=2p_B(2p_B-1)$ so $\|f_B\|^2=4\pi/n_B$. Transport both temporal endpoints into the source frame. In disk coordinates the arriving point $z$ and departing point $w$ give
$$
 G_{\rm rad}(z,w)=\frac{\sqrt{(1-|z|^2)(1-|w|^2)}}{1-\bar z w}.
$$

For this check take the hand difference of $B(I-\mathcal T_B)$, divided by two, in the normalized $f_B$. This is a finite **transfer difference**. The preceding real-time argument concerns the log. Their finite values need not agree.

Rotate $z$ to $\sqrt{x}$ and write $w=(z+a)/(1+za)$ with $a=\sqrt y\,e^{i\theta}$. The temporal radial probability is the one above. The numerator's real part uses $\Re[(\bar G-G)f(w)]=2\Im G\Im f(w)$, with the effective exponent $3/2$. Integrating in angle uses
$$
 \left\langle\frac{\sin^2\theta}{(1+2q\cos\theta+q^2)^3}\right\rangle
 =\frac1{2(1-q^2)^3},\qquad q=\sqrt{xy}.
$$
This follows by integrating the derivative of $\sin\theta/(1+2q\cos\theta+q^2)^2$ and using the geometric series average of the reciprocal denominator. The resulting exact expression is positive,

$$
 J_B=\frac{B(B-1)n_B}{2}
 \int_0^1\int_0^1\frac{x(1-x)^2\,y(1-y)^B}{(1-xy)^3}dx\,dy .
$$

For $B>2$, bound the reciprocal factor between $1$ and $(1-y)^{-3}$. The elementary integrals give
$$
 \frac{B(B-1)n_B}{24(B+1)(B+2)}
 \le J_B\le\frac{B n_B}{24(B-2)}.
$$
Both ends tend to $1/4$. The bounds hold for real $B>2$ as an integral identity, including the integer sequence of physical copy counts.

| Temporal copies | Lower | Direct calculation | Upper |
|---:|---:|---:|---:|
| 16 | 0.110590 | 0.143501 | 0.236979 |
| 64 | 0.204089 | 0.219388 | 0.246224 |
| 256 | 0.237627 | 0.242082 | 0.249031 |
| 1,024 | 0.246847 | 0.248004 | 0.249756 |

For a second numerical implementation expand the denominator. The integral equals $\sum_{n\ge0}(n+1)\operatorname{Beta}(n+2,B+1)/[(n+3)(n+4)]$. After $N$ terms its tail is bounded by $\operatorname{Beta}(N+2,B)$ by summing an upper geometric series. This bounds truncation only. Direct angular quadrature of the complex kernel and the series agreed within $1.71\times10^{-11}$ over the seven tested values. Rescaling the physical unit of time rescales (6). The number $1/4$ is a benchmark for this packet and normalization. No universal coupling constant follows.

## 5 · Which spacetime curvature is being measured?

This section begins with an independently supplied spacetime ansatz. It tests what the same excitation measures **if** its shape is read from that metric. Use a block metric with two commuting spatial symmetries,
$$
 ds^2=g_{ab}(t,x)dx^a dx^b + Q_{IJ}(t,x)dy^I dy^J,\qquad Q=A E^T E.
$$
Transport along the two base directions preserves the transverse plane. For a coordinate vector $Y$ in that plane its parallel transport equation is $\partial_a Y=-\tfrac12 Q^{-1}\partial_a Q\,Y$. In the physical orthonormal frame $Z=\mathcal E Y$, $\mathcal E=\sqrt A E$,
$$
 \partial_a Z=\operatorname{skew}\!\left[(\partial_a\mathcal E)\mathcal E^{-1}\right] Z
 =\begin{pmatrix}0&-1\\1&0\end{pmatrix}\mathcal A_a Z.
$$
The scalar area rate cancels in the skew part. Evaluating it for the triangular $E$ gives exactly (4). The script also calculates this matrix symbolically for both shape coordinates and area. This identifies a rotation of transverse vectors. The area clock, base lapse and conformal factor are not determined by it.

With the convention that the connection on transported components is $d-\mathcal A J$, the vertical Riemann block in that frame is $-F_{xt}J$. For an independent calculation set $P_a=Q^{-1}\partial_a Q$. The coordinate Riemann block along $x,t$ is $-[P_x,P_t]/4$ by differentiating the inverse. The sign here fixes the walk's loop orientation.

### A sharp constraint test

Take the vacuum Gowdy form with area $t$ and base $t^{-1/2}e^{\lambda/2}(-dt^2+dx^2)$. The sign convention corresponds to $t=e^{-\tau}$ and reversing the sign of the $\lambda$ in [Ringström, equations (1)–(5)](https://arxiv.org/pdf/gr-qc/0303051#page=2). If $X=(u_t,v_t)/v$ and $Y=(u_x,v_x)/v$, the two constraints give $\lambda_t=t(|X|^2+|Y|^2)$ and $\lambda_x=2t X\cdot Y$. The marker curvature satisfies $2F_{xt}=\det(X,Y)$. Hence
$$
 \boxed{\lambda_t^2-\lambda_x^2
 =t^2(|X|^2-|Y|^2)^2+16t^2 F_{xt}^2}. \tag{7}
$$
A measured $4t|F_{xt}|>\sqrt{\lambda_t^2-\lambda_x^2}$ rules out joint agreement with this metric identification and vacuum sector. The bound is sharp at equal tangent speeds. Conversely zero curvature permits substantial gravitational-wave energy, for instance a single polarized wave. A nonzero field of this kind can therefore exist even in a vacuum metric. Treating it a second time as independent electromagnetic stress would require a new dynamical argument.

### A nonzero vacuum example with an independent detector calculation

Use the [circular-loop class of Grubišić and Moncrief](https://arxiv.org/pdf/gr-qc/9209006#page=7), with
$$
 S=R(e^{ikx/2})\,\operatorname{diag}(e^r,e^{-r})\,R(e^{ikx/2})^T,\quad k\in\mathbb Z .
$$
The target metric in polar coordinates is $dr^2+\sinh^2 r\, d\phi^2$. Substituting $\phi=kx$ in the wave-map and constraint equations yields
$$
 r''+r'/t+k^2\sinh r\cosh r=0,\quad
 \lambda_t=t(r'^2+k^2\sinh^2r),\quad\lambda_x=0,\quad
 F_{xt}=\tfrac{k}{2}\sinh r\,r'.
$$
Take $k=2$, $t_0=1.2$, $r_0=0.45$, $r'_0=k\sinh r_0$. This saturates (7) at the center. The reference $F_{xt}=0.43308638545$ is in **radians per coordinate area**. Divide by $2\pi$ to use turns.

For spacing $\epsilon$ the two selected paths bound a strip of area $2\epsilon^2$ between $t_\pm=t_0\pm\epsilon/2$. Their common tail cancels after phase normalization. The classical control uses a fresh marker swap at each active spatial or temporal edge and reconstructs the angle from (3). The two transverse indices are passive position tags. It does not assume that the unmodified three-axis Weyl dispersion is that of the curved metric.

The exact finite polar angle is $2[f(r(t_+))-f(r(t_-))]$ with $f(r)=\arctan(\cosh r\tan(k\epsilon/2))$ for the small angles used here. To see this use the frame $\operatorname{diag}(e^{r/2},e^{-r/2})R(e^{-ikx/2})$, in which a temporal stretch has no rotation. Formula (1) in its general matrix form gives the horizontal angle $-f(r)$. In contrast, integrating the continuous curvature gives $k\epsilon[\cosh r(t_+)-\cosh r(t_-)]$. The difference is $O(\epsilon^4)$ for this symmetric strip. Identifying an endpoint overlap with transport along an arbitrary finite spacetime path would miss it.

| Spacing | Walk angle divided by area | Absolute error | Smallest survival probability |
|---:|---:|---:|---:|
| 0.240000 | 0.39047139 | 0.04261499 | 0.895270 |
| 0.060000 | 0.43030445 | 0.00278193 | 0.991488 |
| 0.015000 | 0.43291203 | 0.00017435 | 0.999429 |
| 0.003750 | 0.43307549 | 0.00001090 | 0.999964 |
| 0.0009375 | 0.43308570 | 0.00000068 | 0.999998 |

The numerical solution of the reduced equations, direct vertical Riemann block and full walk supply three checks. The analytic curvature and direct block agreed within $4.5\times10^{-16}$ at 77 points. The detector error decreased by approximately four per halving. The probabilities are model probabilities without counting noise. As in the previous film experiment, taking smaller loops amplifies phase-estimation errors after division by area.

## 6 · What this resolves for UnifiedTheory

**Geometry can generate a phase without a separately supplied gauge field.** The same real marker data determine an intrinsic two-component response and a possible traveling mode. A closed path of shapes records oriented hyperbolic area. The finite geometry calculation includes reciprocal dynamics. A live metric sector in a different part of the project would still need the marker identification or a derivation of its own corresponding response.

**The clock-rate hypothesis is stricter.** The [earlier circulation argument, §9](CLOCK_FILM_UNIFIEDTHEORY.md) concerns a global, nowhere-zero, gauge-invariant one-form with specified boundary directions. Here $\mathcal A$ changes by $d\theta$ under a frame rotation. It can be made zero at a given point. A candidate $\alpha=(d\varphi-\mathcal A)/(2\pi)$ becomes invariant if a physical reference phase transforms by $\varphi\mapsto\varphi+\theta$. Its curl would be $-F/(2\pi)$. Nothing above ensures that such a reference exists without zeros, is timelike, satisfies the required boundary behavior, or realizes that four-manifold. The circular-loop metric lives on a different history. A local curvature observation alone cannot settle the earlier topology question.

**A single pair of shape coordinates fails a general electromagnetic test.** Even extending $u,v$ to depend on all four coordinates, the field in (4) is a single exterior product, so $F\wedge F=0$. For instance $dt\wedge dx+dy\wedge dz$ has nonzero square and cannot occur. The displayed construction is an induced $SO(2)$ frame connection with a circular representation. There is no independent photon here. The single pair also gives zero flux through a closed two-surface when its chart and frame are globally defined. Additional shape planes or varying transverse subspaces would change the test, but recovering Maxwell dynamics, its sources and a common gravitational coupling would still require proof.

**A falsifiable next comparison.** Calibrate the marker by its covariance. On each triangle measure the oscillator exchange and perturb both ends of the vacuum energy independently. Equation (2) predicts a squared phase without fitting a link angle. Then change the sign of the excitation and mirror the shape packet. The signed change must reverse and geodesic controls must vanish. Only after this test should one compare (7) with an independently measured base metric. A failure of (2) tests the proposed carrier, while a failure of (7) after (2) passes tests its identification with this vacuum spacetime sector.

## Verification boundary

* The [first Lean file](UnifiedTheory/Audit/ShapeClockConnection.lean) contains 14 audited declarations. They include derivatives of the nonseparable log kernel, the finite doubling identity, matrix reductions of the oscillator integral, triangle arithmetic, the constraint identity and the four-dimensional obstruction.
* The [second Lean file](UnifiedTheory/Audit/ShapeClockReadout.lean) contains 11 audited declarations. They include probability reconstruction, the path deficit, disk-coordinate identities, the pointwise integral comparison and the squeeze limit **conditional on the displayed scalar bounds**. All 25 reports use only standard Lean axioms.
* [The script](scripts/shape_clock_connection.py) uses the existing walk's spin projectors and lattice permutations, the two-shear carrier functions, symbolic differentiation, Gaussian quadrature, full spin and geometry propagation, independent disk tests and the vacuum-wave integration. [The data](data/shape_clock_connection.json) record the settings and numerical outputs.
* The Hilbert-space interpretation, integrals, operator convergence, spacetime derivation and physical choice of probe are written arguments or assumptions. No complete Einstein evolution of the microscopic geometry, continuum spatial limit, or experimental identification with nature is claimed.
