# Mixed curvature of the shear and shift vacuum

In the [scalar–Proca stationary model](STATIONARY_SIGNED_VACUUM.md), take a torus of side \(2\pi\), the axial shear \(q_{xx}=e^{2\sigma f},\ q_{yy}=e^{-2\sigma f}\), and the shift \(b f(e_x-e_y)\) with \(f=\sqrt2\cos(kz)\) and \(k\ne0\). The finite-regulator ground-state curvature convention here is \(2\operatorname{Im}\langle\partial_\sigma\Omega|(1-P_\Omega)|\partial_b\Omega\rangle\). In fixed coordinate-form canonical variables it has a negative cubic divergence in the inverse forward-lattice spacing. Static energies alone leave this mixed coefficient undetermined. [Executable calculations](scripts/tensor_stationary_tt_shift_berry.py)

## Finite vacuum calculation

On the flat cell let \(s_j=(e^{iap_j}-1)/a\), \(t=s(p+k e_z)\), \(\omega_s=(m^2+|s|^2)^{1/2}\). For each Fourier transfer and real boson the pair vertex matrix of a quadratic perturbation \(G'\) is \(v_-(t)^\dagger G'(t,s)v_+(s)\), where
\[
 v_\pm(s)=\frac{1}{\sqrt{2\omega_s}}
 \binom{K_s^{1/2}}{\pm i\omega_s K_s^{-1/2}},\qquad
 K_s=I+ss^\dagger/m^2
\]
for Proca, and \(K_s=1\) for a scalar. Its curvature is the imaginary part of the Hilbert–Schmidt product of the two vertices divided by \((\omega_s+\omega_t)^2\), summed over both normalized cosine transfers and all momenta. The pair-counting factor of one half cancels the factor two in the curvature convention.

For the CAR use \(h=iLJL^\dagger\) for differentiating the occupied projector. Its eigenvalues at zero strain and shift are \(-\omega_s,0,+\omega_s\). The actual positive guard acts only on the zero subspace for every source setting. Its energy changes the transition matrix elements and denominators together and leaves the entire occupied projector fixed. The occupied curvature contribution per transfer is
\[
 2\operatorname{Im}\operatorname{Tr}P_-(s)h'_\sigma(s,t)
 \left[\frac{P_+(t)}{(\omega_s+\omega_t)^2}+\frac{P_0(t)}{\omega_s^2}\right]h'_b(t,s).
\]
Right multiplication of \(L\) by a symplectic choice of canonical frame leaves \(h\) invariant. Holding fixed the metric-orthonormal canonical fields instead of coordinate one-forms can change the oscillator answer.

For \(k=1,\ m_j=.8\sqrt j,\ j=1,\ldots,4\), using the stated physical multiplicities gives the following per-volume values.

| Grid | All oscillators | CAR active excitations | CAR guard-subspace excitations | Total |
| --- | ---: | ---: | ---: | ---: |
| \(3^3\) | +0.029599 | +0.000935 | −0.141626 | −0.111092 |
| \(5^3\) | +0.226187 | +0.004692 | −0.797418 | −0.566538 |

An independent \(3^3\) test takes overlaps of the filled Slater determinant around a rectangle of side 0.0014 in the actual two parameters. For one Proca CAR at the lightest mass, with both guards \(\eta=.47,2.3\), it gives \(-0.049078571\) against the spectral derivative \(-0.049078546\).

## Leading coefficient

Use dimensionless lattice slopes \(s_j=e^{i\theta_j}-1\) and dimensionless mass \(am\) in this paragraph. Write \(r=|s|\), \(D=|s_x|^2-|s_y|^2\), \(P=|s_x|^2+|s_y|^2\), \(A=\operatorname{diag}(-1,1,0)\), and \(b_0=(1,-1,0)\). At almost every fixed lattice momentum, \(t\to s,\ am\to0\). At coincident momenta the normalized shift pair matrix is \(i\operatorname{Re}(b_0\cdot s)I\). In coordinate-form variables the trace of the Proca shear pair matrix equals the scalar shear pair matrix, \(s^\dagger A s/\omega_s\). Indeed, the canonical flat identity \(KV=\omega_s^2 I\) extends to uniform shear with the physical frequency, and \(K'_\sigma=-2A\). Differentiating the identity gives
\[
 \operatorname{tr}B_\sigma=3\partial_\sigma\omega_s-\omega_s\operatorname{tr}(K^{-1}K'_\sigma)
   =s^\dagger A s/\omega_s .
\]
Since \(\operatorname{Re}(b_0\cdot s)=-D/2\), the limiting oscillator curvature per scalar or Proca species is \(D^2/(8r^3)\).

For the homogeneous massless CAR principal symbol, split the rows into the mass and curl outputs (coordinate sector) and the momentum and divergence outputs (momentum sector). The active operator has off-diagonal block \(iH\) with
\[
 H=\begin{pmatrix}0&s\\ s\wedge&0\end{pmatrix},
 \qquad H'_\sigma=\begin{pmatrix}0&As\\ (As)\wedge&0\end{pmatrix}.
\]
The shear changes the massless principal slope to \(As\). The shift derivative is confined to the momentum sector. On its three-dimensional active subspace it is a scalar, \(-2\operatorname{Im}(b_0\cdot s)I\), while the imaginary part of the active trace of \(H^\dagger H'_\sigma\) vanishes. This gives zero active-to-active curvature. To compute the other transitions the momentum-sector guard projector is \(D_p=\operatorname{diag}(ss^\dagger/r^2,0)\), and the momentum one-form block of \(h'_b\) is \(i(C-C^\dagger)\), \(C=(b_0\cdot s)I-s b_0^T\). Multiplying the negative projector with \(h'_\sigma D_p h'_b\) gives
\[
 B_{\rm F,guard}=-\operatorname{Im}\operatorname{Tr}(H^\dagger H'_\sigma D_p h'_b)/r^3
 =-\operatorname{Re}\!\left[b_0^T(I-ss^\dagger/r^2)As\right]/r
 =-P/(2r)+D^2/(2r^3).
\]
For a scalar CAR the momentum row is itself active. The shift derivative is confined to that single row and the active trace for shear is real, giving zero in this limit.

The transfer can be replaced by its coincident principal limit in the normalized sum. At fixed physical \(m>0,k\), the two dimensionless frequencies have bounded ratio, since \( |t-s|\le a|k|\). In the coordinate oscillator shear vertex \(\|s\wedge K_s^{1/2}\|\le |s|\), \(am\|K_s^{1/2}\|\le\omega_s\), and \(\|K_s^{-1/2}\|\le1\) bound both kinetic and potential terms. For the shift matrix \(C(s,t)=(b_0\cdot s)I+(t-s)b_0^T\), one has \(C(s,t)s=(b_0\cdot s)t\). Splitting into transverse and longitudinal inputs therefore bounds \(K_t^{-1/2} C(s,t)K_s^{1/2}\) by a constant times \(|s|+|t|\). These formulas also extend continuously to zero mass at \(s=t\ne0\) in the vertices divided by the frequency. In the CAR blocks \( (s\wedge)s=0\) and its variation cancel every apparent inverse-mass term. The derivatives of the shifted and sheared active operator are bounded by a constant times \(\omega_s+\omega_t\). The curvature summands stay bounded including near the isolated zero. On a compact subregion separated from that zero convergence is uniform. The excluded small region then gives a vanishing fraction of the mode count. This justifies the Brillouin integral for fixed physical masses and wave number, including at fixed torus size.

The model contains 14 scalar oscillators, 6 Proca oscillators, 7 scalar CAR bands and 3 Proca CAR bands. Its curvature density consequently satisfies
\[
 a^3 B_{\sigma b}/V\longrightarrow
 \int_{[-\pi,\pi]^3}\left(4D^2/r^3-3P/(2r)\right)\frac{d^3\theta}{(2\pi)^3}
 \simeq -1.041264 .
\]
The sign is robust to quadrature error. Write \(x_j=|s_j|\). The functions \(D^2/r^3\) and \(P/r\), extended by zero at the origin, are Lipschitz with Euclidean constants at most 7 and 3 in \(x\), and \(\theta\mapsto x\) is 1-Lipschitz. The \(256^3\) midpoint estimate therefore has absolute error at most \(32.5\sqrt3\pi/256<0.691\). The finite calculation uses the forward difference and base-site contraction. Spatial inversion maps the forward derivative to minus the backward derivative and changes the sign of the shift while preserving the axial shear and the cosine profile. Choosing both bond orientations in independent reflection-related copies cancels this mixed curvature at every cutoff. The coefficient is consequently sensitive to the microscopic treatment of reflection.

## Eliminating one auxiliary shift

Suppose \(b\) is varied as a single unconstrained auxiliary parameter in the adiabatic effective action and the quadratic expansion is performed at a fixed regulator first. Let \(K_{bb}\) be its static energy Hessian density. The stationary determinant has \(K_{bb}\to K_b<0\) for the transverse profile at fixed mass ratios on the specified four-mass trajectory. At \(k=1\) and \(m_j=.8\sqrt j\), for instance, the continuum transverse susceptibility has this sign. Periodic finite-volume corrections can be controlled by taking a sufficiently large torus with fixed nonzero \(k\). The coefficient of \(\dot\sigma^2/2\) after eliminating \(b\) is \(I_{\sigma\sigma}+ (B_{\sigma b}/V)^2/K_{bb}\). The pure shear inertia is \(O(a^{-2})\) at fixed masses: the same bounded normalized derivatives gain one inverse physical excitation energy, at most \(1/\omega_{\rm physical}\); its momentum sum per volume is \(O(a^{-2})\) in three dimensions. It follows that this two-parameter elimination generates negative inertia of order \(a^{-6}\) when \(K_b<0\). The inference assumes the adiabatic expansion before the cutoff limit. The full constrained propagator, an oppositely oriented paired regulator, and models with added microscopic velocity terms require their own analyses. [Fixed-clock shear inertia](STATIONARY_TT_WAVE_TEST.md) · [Sign of the stationary shift Hessian](STATIONARY_SIGNED_VACUUM.md)

There is a time-resolved consequence when both sources are promoted to independent passive coordinates with bounded nonnegative bare inertias. Write \(K_s>0>K_b\) for the limiting static Hessian densities and \(\mathfrak b\) for the Brillouin average above. The static cross Hessian vanishes because the stationary energy is even in the shift. On the imaginary-frequency axis set the real-time growth rate to \(\lambda=c a^3\). The symmetric dynamical corrections are \(O(\lambda^2 a^{-2})\), since the same normalized matrix bounds apply also to the shift inertia. Cauchy–Schwarz in the spectral sum bounds the change in the odd coefficient from its zero-frequency value by \(O(\lambda^2 a^{-2}/\Delta_*)\), with \(\Delta_*>0\) a uniform coupled excitation gap at fixed masses. Thus, uniformly for \(c\) in compact sets, the determinant of the two-source inverse propagator per squared volume tends to \(K_s K_b + c^2\mathfrak b^2\). Its sign changes at positive \(c\), so a growing linear mode has \(\lambda/a^3\to\sqrt{-K_sK_b}/|\mathfrak b|\). This conclusion assumes no additional slow geometric modes or velocity terms that alter the limiting quadratic kernel.
