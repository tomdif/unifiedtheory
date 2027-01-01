# Nonlinear optical focusing distinguishes three face-flux models

The transverse-traceless three-wave amplitude tests only the radiative part of gravity. A finite shear pulse also changes the physical area of a transverse pencil of rays. This test can be performed in closed form in the proposed positive face-flux theory, including the equation for its longitudinal scale. The torsion-free, flat-link and constrained versions have different outcomes.

## Compatibility of a single coarea field

For a spatial coframe \(e^a\) and its metric \(q\), define the internal-vector-valued face flux \(B^a=*_{q} e^a\). If the connection in its spatial Hodge energy is the torsion-free connection of the very same coframe, then \(d^\Omega B^a=\delta^\Omega B^a=0\) for every coframe. The metric connection preserves both the coframe with its internal index and the spatial Hodge star. A torsion-free Hodge energy of a separate perturbation can be nonzero. Substituting the full coarea in that perturbation formula changes the result.

There is a pointwise uniqueness statement here. An algebraic natural construction of an internal-vector-valued two-form from a single oriented triad, covariant under coordinate changes and internal rotations, is a constant multiple of \(*e^a\). At the identity coframe, Hodge duality identifies its value with a three-by-three matrix commuting with all rotations. This matrix is scalar. Transitivity of the change of frame fixes the construction on all invertible oriented triads. If higher derivatives of the metric are admitted, a regular covariant correction built only from the torsion-free metric starts at curvature order in normal coordinates. Squaring its first derivative cannot restore the missing two-derivative flat spin-wave stiffness.

Even treating the connection as an *independent algebraic variable* and integrating it out has a simple answer. At an orthonormal point parametrize its difference from the compatible connection by \(A_{ic}\) acting by the vector cross product. The spatial quadratic form \(\|d^\Omega B\|^2+\|\delta^\Omega B\|^2\) has, in these coordinates, eigenweights \(4,3,1\) on the trace, antisymmetric and symmetric traceless parts of \(A\). Indeed \(*d^\Omega e=(\operatorname{tr}A)I-A^t\) up to orientation sign, while \(*d^\Omega B\) contracts the antisymmetric part and contributes twice its squared norm. Integrating this strictly positive Gaussian with a translation-invariant connection measure removes the compatible connection by translation of the integration variable. The remaining local determinant may depend on the algebraic coframe normalization. It supplies zero curvature stiffness. This last argument concerns an auxiliary connection without its own derivatives.

## A flat independent connection and an exact wave

A different theory keeps a flat internal connection. In a gauge where it is zero, use the time kinetic energy of the coordinate two-form \(B^a\) and the spatial energy \((\|d e\|^2+\|dB\|^2)/2\), with the instantaneous metric norms and spatial volume. These terms give a positive wave model. Its pure on-shell three-tensor amplitude agrees with Einstein's at a common normalization. Here we vary the coframe that supplies the metric to the same action. [Three-graviton amplitude and finite-spin hopping](FACE_FLUX_TIDAL_RESPONSE.md)

Take the diagonal triad \(A\,dx,B\,dy,C\,dz\), with \(A=e^{U/2+s}, B=e^{U/2-s}, C=e^w\). The letter \(B\) in this diagonal ansatz denotes the second transverse scale factor. The measured transverse area is \(AB=e^U\). The three coordinate fluxes are \(BC,CA,AB\). For arbitrary dependence on \(t,z\), the action density per coordinate transverse area is
\[
 \mathcal L=\frac{e^{U+w}}2\left[
 \frac32\dot U^2+2\dot U\dot w+2\dot w^2+2\dot s^2
 -e^{-2w}\left(\frac32 U_z^2+2s_z^2\right)\right].
\]
The kinetic terms come from the three logarithmic flux rates. The two transverse coframe curls supply \((\partial_z\ln A)^2+(\partial_z\ln B)^2\), and the face divergence adds \((\partial_z\ln AB)^2\). Reflections of the transverse axes preserve this diagonal sector under simultaneous frame and coordinate transformations. In any larger coframe sector the diagonal variations still give necessary equations.

Vary \(U,s,w\) independently *before* setting \(w=0\) and making all profiles functions of \(u=t-z\). The \(U\) and \(s\) equations are then identities, and the \(w\) equation gives
\[
 U_{uu}=+\tfrac12 U_u^2+2s_u^2 .
\]
For the spacetime metric with the same rods and a unit clock, \(R_{uu}=-A_{uu}/A-B_{uu}/B\). Vacuum general relativity gives
\[
 U_{uu}=-\tfrac12 U_u^2-2s_u^2 .
\]
Starting from a flat region, the area expands after the pulse in the positive flat-link model and contracts in the Einstein solution. For arbitrary smooth \(s(u)\), the GR radius \(e^{U/2}\) and the **reciprocal** radius \(e^{-U/2}\) of the face model solve the very same linear equation \(r_{uu}=-s_u^2r\) with the same initial data. Thus the measured areas are exact reciprocals up to the first caustic. Neither a constant rescaling of the shear nor a reversal of the null parameter changes the sign. This is a planar local comparison in an open longitudinal geometry. A single traveling packet on a closed torus has additional global constraints. [Closed-box momentum and expansion conditions](PERIODIC_TENSOR_WAVE_CHARGES.md)

## A flat-spacetime measurement selects the missing sign

Consider the parity-even two-derivative family carried by the same three diagonal rods. Normalize its kinetic form in the local unit clock to
\(a\sum_{i=1}^3\dot L_i^2+b(\sum_i\dot L_i)^2\), where \(L_i=\ln(A,B,C)_i\) and \(a>0\). The volume multiplies the form with the factor \(1/2\). This is the restriction of the two isotropic quadratic forms on a symmetric extrinsic velocity. Let the spatial form be \(e^{-2w}(c U_z^2+2a s_z^2)\). Transverse axis exchange removes a cross term, and the shear speed sets the second coefficient. These are assumptions about the effective action, including its measure. They can be tested even on flat space.

1. Relabel Minkowski time by embeddings \(T=t+\epsilon f(t,z)\), with a smooth compact pulse and unchanged Cartesian spatial coordinates. Use the induced lapse and shift, so the rates in the kinetic form become the true normal rates. Each slice has a rank-one extrinsic curvature: the only principal curvature is \(\pm\epsilon f_{zz}/(1-\epsilon^2f_z^2)^{3/2}\). The transverse scale factors and their spatial derivatives are constant. The pulled-back four-volume density is \(1+\epsilon f_t\). Thus any \(a+b\ne0\) assigns a nonzero bulk action to a compact relabeling of flat space, proportional at leading order to \((a+b)\epsilon^2\int f_{zz}^2/2\). A boundary term integrates to zero for this experiment. Invariance of the full history under this change of slicing fixes \(b=-a\) in this family. For this conclusion the lapse completion must contain no independent terms involving derivatives of the lapse or shift that also respond to the same embedding. Full spacetime diffeomorphism invariance with an ordinary metric has this property; foliation-dependent effective actions can require additional measurements.
2. Now impose a constant Lorentz boost in the \(t,z\) plane on a prescribed varying transverse area with flat longitudinal metric. Both \(s\) and \(U\) are scalars under this boost. The quadratic local response in \(U\) must contract its derivatives with the same longitudinal Minkowski metric. This requires \(c=a/2+b\). The off-shell area test uses a different input from the already measured shear-wave speed.

For general \(a,b,c\) the unrestricted variation on the null profile includes
\[
 (a/2+b-c)(U_{uu}+U_u^2/2)=0,\qquad
 b U_{uu}=(a/2-b+c)U_u^2/2+2a s_u^2 .
\]
After the boost condition, any model with \(b\ne0\) gives \(U_{uu}=(a/b)(U_u^2/2+2s_u^2)\). The flat slicing test now gives exactly the Einstein sign and coefficient for every pulse amplitude, without using the Einstein equations to fit a coefficient. The resulting unreduced quadratic kinetic form is indefinite. For a strictly positive form one needs \(b>-a/3\). Within this class a negative focusing coefficient would then have magnitude greater than three times the Einstein value. The face model has \(a=b=1\): it fails the compact flat-slicing test even before one uses a gravitational wave. The flat test describes the symmetry that a microscopic clock must realize; prescribing the clock to obey it is an additional assumption.

The four-spin cell gives a direct measurement of the flat-slicing cost. With five equal exchange bonds, the ground singlet, the second singlet and the spin-two quintet have energies \(-7J/4,-3J/4,5J/4\). Use an equally calibrated coherent trace and shear readout. If the trace and shear excitation gaps from the reference are \(d_t,d_s\), eliminating their momenta gives a velocity coefficient proportional to the reciprocal gap. A unit rank-one velocity has squared trace and shear projections \(1/3,2/3\), so its cost relative to a unit shear is \((2+d_s/d_t)/3\). In the ground state the gaps are \((J,3J)\), giving cost \(5/3\). In the second singlet they are \((-J,2J)\), giving zero exactly. This identifies a cell excitation that can supply the signed trace response. Its dynamical selection as a physical clock in an interacting vacuum remains open. Positive channel recalibrations around the ground state preserve its positive signature. [Five-bond spectrum and coherent readout](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

There is a useful conditional extension to both polarizations and crossing waves. Write the transverse metric as \(G=e^U M\), \(\det M=1\), and the Lorentzian metric of the remaining two coordinates as \(\gamma\). Suppose the reduced two-derivative action is covariant on this two-dimensional base, covariant under constant changes of transverse coordinates, parity even, has no potential, twists or extra fields, and is extensive in transverse coordinate area. Transverse congruence fixes the invariant shape bilinear up to scale (the two trace-free symmetric directions are an irreducible rotation plane), and prohibits a scalar–shape cross term. Rescaling the transverse coordinates fixes the measure dependence to \(e^U\), up to a boundary term. The only independent bulk terms are then the base scalar curvature, the squared area gradient and the invariant shape gradient. Matching them to the just determined homogeneous kinetic form gives
\[
 \frac a2\int \sqrt{-\gamma}\,e^U\left[
 R[\gamma]+\tfrac12(\nabla U)^2
 -\tfrac14\operatorname{tr}(M^{-1}\partial_\alpha M\,M^{-1}\partial^\alpha M)
 \right]d^2x .
\]
For instance \(R[\gamma]=2(\ddot w+\dot w^2)\) in a homogeneous unit clock, and integration by parts supplies the required \(-a e^{U+w}\dot U\dot w\). The normalized diagonal shape gives \(\operatorname{tr}[(M^{-1}\dot M)^2]=8\dot s^2\), where the trace is of the matrix square. Direct contraction on a block metric gives
\(R_4=R[\gamma]-2\Box U-\tfrac32(\nabla U)^2-\tfrac14\operatorname{tr}(M^{-1}\partial_\alpha M\,M^{-1}\partial^\alpha M)\).
Integrating its divergence with the same area weight reproduces the displayed action, the Einstein reduction with two orthogonally transitive commuting spacelike symmetries. Varying the base metric retains both longitudinal constraints. This conditional identification does not establish the required clock symmetry in the spin vacuum.

## Which variable enters the scalar constraint?

Simply retaining the earlier spin rows on the raw densitized face coordinate also fails. In the matrix chart \(b=(\det e)e^{-t}=I-\lambda Q_{\rm raw}\), one has \(b_{zz}=AB\) on this ansatz. The original row \(D Q_{\rm raw}=0\), \(D Q=iQk\), fixes the spatially varying part of \(Q_{{\rm raw},zz}\) to zero for an axial wave. It would discard the varying physical area entirely. The trace convention makes no difference on a linear TT wave, which explains why a three-TT test misses this issue.

One local alternative uses the symmetric metric coordinate \(h=\lambda^{-1}\log e\), with its canonically transformed momentum. To linear order, \(h=Q_{\rm raw}-I\operatorname{tr}(Q_{\rm raw})/2\). Pulling the scalar row \(\mathcal B h=|k|^2\operatorname{tr}(P_\perp h)\) back to \(Q_{\rm raw}\) gives \(-k^tQ_{\rm raw}k\), another local second difference. The vector coordinate row becomes \(D Q_{\rm raw}-i k\operatorname{tr}(Q_{\rm raw})/2\). This changes the normal directions selected by the sources.

The flat-face quadratic wave in the \(h\) chart also changes the calibration of the source coupling. In units with the free TT normalization equal to one, its unpinned kinetic Hamiltonian is \([P:P-(\operatorname{tr}P)^2/4]/2\). Its potential is
\[
 \frac{|k|^2}{2}\big(\|h\|^2+(\operatorname{tr}h)^2-2(\operatorname{tr}h)h_{nn}\big).
\]
These expressions follow from \(\delta b=\lambda(I\operatorname{tr}h-h)\) and the two positive exterior derivatives. Retain the source family \(D h=0, DP=d g j,\ \mathcal B h=c g\rho,\ \mathcal B P=e_0g\dot\rho\), and \(g h:(S+b_0\rho I)\). Between conserved sources the coefficients of \(|j_T|^2,\rho\operatorname{tr}S\) remain \(2d^2,c\) in the doubled energy convention. Those of \(|j_L|^2,\rho^2\) now read
\[
 J=d^2-c+e_0^2/2-e_0 c-(d+e_0)^2/4,\qquad C=3c^2/2+2cb_0 .
\]
The correction to \(J\) is the trace of the constrained momentum, and that to \(C\) is the transverse trace stiffness. Applying the [spatial analyticity test](SIX_COMPONENT_CAUSAL_EXCHANGE.md) gives \(d^2=1,c=-1,J=3/2,C=-1/2\). On the branch \(d=+1\), this fixes \(e_0=-1,b_0=1\). The independent sign \(d=-1\) permits \(e_0=-3\pm2\sqrt2\) with the same doubled energy kernel. The old coefficient \(b_0=1/2\) from the Frobenius kinetic and gradient model cannot be carried over to the face Hamiltonian. The overall TT gain remains an input.

For a primitive matter coframe \(q=I+2\lambda h+\cdots\), the linear coupling convention of the six-component calculation is \(g=-\lambda\). If the newly calibrated scalar row is sourced by the *wave's own* free energy density, write its linear TT component as \(h_{xx}=-h_{yy}=f(u)\). Then \(s=\lambda f+O(\lambda^2)\), \(\rho_{\rm wave}=2 f_u^2\), and \(\mathcal B=-\partial_z^2\operatorname{tr}_\perp\) on axial waves. On zero incident area slope this gives
\[
 U_{uu}=-2\lambda^2 f_u^2+O(\lambda^3)
\]
in the log-coframe chart. Using \(e=I+\lambda h\) changes the local readout by \(-\lambda^2 f^2\). A density improvement by \(-(f^2)_{uu}\) restores the same pointwise result; for a compact pulse it leaves the integrated leading memory unchanged. For \(s=0.06\sin^4(\pi u)\) on \([0,1]\), the exact log-area slopes at the exit were \(-0.04480263\) in GR and \(+0.04480263\) in the flat-link action. The proposed sourced scalar row gives \(-0.04441322\) to quadratic order. Halving the pulse amplitude reduces its absolute discrepancy by a factor approaching sixteen.

This calculation shows where a constraint reaction has to enter and verifies its leading measured coefficient on one wave. It assumes the wave energy feeds the same scalar row as matter, a canonical chart choice, and longitudinal boundary data. The unconstrained face Hamiltonian itself gives the opposite evolution; the selected reaction needs a microscopic dynamical origin. [Euler–Lagrange equations and optical pulse check](scripts/tensor_coarea_optical_focusing.py)

## A clock-conditioned measurement on the physical vacuum

A local change of slicing can have a nonzero extrinsic curvature in flat spacetime even when every invariant rod reading agrees. One proposed implementation instead identifies that curvature with a rate of change of a definite spin length observable. These two propositions can be distinguished using two readings of the same observable. The calculation below applies to motion under an autonomous microscopic Hamiltonian, and to measurements on a separate internal clock.

Let \(H\) have ground vector \(\Omega\), energy \(E_0\), and gaps \(s_n=E_n-E_0>0\). In units with \(\hbar=1\), prepare a tangent \(\Omega+\epsilon\delta+O(\epsilon^2)\) with proper normalization. Its quadratic excess energy is \(\sum_n s_n|\delta_n|^2\). For Hermitian rods \(Q_i\), minimize that energy at fixed first-order vector of rates \(v_i\). For instantaneous rates the result is
\[
   E_{\min}^{(2)}=\tfrac14 v^t S^+v,\qquad
   S_{ij}=\mathrm{Re}\sum_n s_n\langle\Omega|Q_i|n\rangle\langle n|Q_j|\Omega\rangle .
\]
Here \(v\in\mathrm{ran}\,S\); a velocity outside the range is inaccessible to first order. Each rate is twice a real linear functional of \(\sqrt{s_n}\delta_n\), whose Gram matrix is \(S\). The least-norm solution gives the formula and attains the infimum for a finite system. The same matrix equals half the symmetrized-in-expectation double commutator \(\tfrac12\langle[Q_i,[H,Q_j]]\rangle\) at the ground. Degenerate zero-energy states contribute no rate. In an internally rotation-invariant two-cell model use the staggered difference of equally normalized rods that take each cell ground singlet to its other singlet or to one of the five shear states. Coupling one constituent of each cell by an isotropic Heisenberg exchange entangles the ground. The scalar and the five equivalent shear weights are now \(S_t,S_s\); the cost of unit rank-one velocity relative to unit shear is \((2+S_s/S_t)/3\). Whenever both channels are accessible this is at least \(2/3\), independent of the strength of entanglement. The statement requires a positive physical energy and this calibration of the rods.

For the rate obtained from readings at times zero and \(T>0\), the same variational proof replaces \(s_n\) in the Gram matrix by
\[
     g_T(s_n)=\frac{4\sin^2(s_n T/2)}{s_n T^2}.
\]
For one rod the resulting scalar \(S_T\) measures the largest squared rate per four units of preparation energy. Since \(g_T(s)\le\min(s,4/(sT^2))\le 2/T\), it is bounded by \(2\,\mathrm{Var}_\Omega(Q)/T\) irrespective of interaction strength or a spectral gap. Thus finite-duration readings retain a cost at finite vacuum noise even when an instantaneous velocity can be made arbitrarily cheap. This endpoint result is a response to state preparation with subsequent autonomous evolution. Externally driving or redefining a rod can supply an independent velocity.

There is a stronger result for the actual constrained spin length. At fixed box let a positive interacting Hamiltonian obey the native form inequality \(H_R\ge\Gamma R^2\sum_\mu(CB)_\mu^\dagger(CB)_\mu\), with a bounded absolute ground energy as \(R\) grows. For a real normal direction \(\ell=C^t y\), put \(b=y^tCB\), \(Q=(b+b^\dagger)/\sqrt2\). One has \(\|b\psi\|\le\|y\|\|H_R^{1/2}\psi\|/(R\sqrt\Gamma)\), hence the pseudoinverse bound \(\|H_R^{-1/2}b^\dagger\|\le\|y\|/(R\sqrt\Gamma)\). The range of \(b^\dagger\) is orthogonal to the energy kernel. Since \((E_0+s)g_T(s)\le2E_0/T+4/T^2\), applying \(\sqrt{g_T(H_R-E_0)}\) to \(b^\dagger\Omega\) and \(b\Omega\) separately gives
\[
 S_T(Q)\le \frac{\|y\|^2}{2\Gamma R^2}
 \left(\sqrt{2E_0/T+4/T^2}+\sqrt{2E_0/T}\right)^2 .
\]
At fixed duration the quadratic cost for a specified nonzero normal rate therefore grows at least as \(R^2\). The shear belongs to \(\ker C\) and is outside this bound. In the single guarded spin channel the only vacuum line has gap \(d=\Gamma R^2+1-1/R+1/R^2\) and weight \(1/2\). Its instantaneous Gram coefficient is \(d/2\), whereas its finite-duration coefficient is \((1-\cos dT)/(dT^2)\). This gives both opposite scalings in the same microscopic vacuum. The fixed-box assumptions include a positive pin. The estimate does not claim uniformity as \(k\to0\) or volume grows. [Original operator and ground-energy bound](FINITE_SPIN_STATIC_GAUSS.md)

The same normal length can be read conditional on **any clock kept on separate degrees of freedom**. This test does not require that the system moves in laboratory time. Allow a shifted row \(A=CB-\eta\), where the source can itself be an operator. Write \(b=y^tA\) and \(Q_{\rm res}=(b+b^\dagger)/\sqrt2\) for the residual of the physical length relative to its source. Suppose the same positive form bound holds with \(A\). For a joint state of absolute mean energy \(E\), measure the clock with Kraus operators \(K_j\) complete in squared norm. Let \(p_j\) and \(m_j\) be the probability and the post-measurement expectation of \(Q_{\rm res}\). If every clock operation commutes with \(b\), then
\[
       \sum_j p_j |m_j|^2 \ \le\ 2\|b\psi\|^2
       \ \le\ \frac{2\|y\|^2E}{\Gamma R^2}.
\]
Indeed \(p_j |m_j|^2\le2\|bK_j\psi\|^2\) by Cauchy–Schwarz. Completeness evaluates the sum exactly on the right of this first bound. Purification includes mixed states, outcome refinement covers multiple Kraus operators per reading, and integration covers continuous phase clocks. For a clock that acts directly on the rods, the RMS is at most \(\sqrt2(\|b\psi\|+(\sum_j\|[b,K_j]\psi\|^2)^{1/2})\). This gives a quantitative disturbance test. At finite energy the probability of seeing an unsourced length larger than \(d>0\) is at most \(2\|y\|^2E/(\Gamma R^2d^2)\). The probability dependence is attainable in order with a rare excited event. Ordinary phase conditioning gives an order-\(1/R\) RMS on a bounded-energy entangled spin–clock state.

Thus an internal clock can carry a signed relational phase while these unshifted stiff rows continue to suppress every reliably measurable longitudinal length. A joint construction needs an operator in the source rows that actually moves with the clock, a noncommuting measurement with a derived physical interpretation, or a different identification of slicing with the invariant rods. The estimates apply even if extra positive interactions entangle the vacuum, provided the displayed form inequality and energy bounds still hold. [Endpoint and conditional-clock checks](scripts/tensor_clock_rod_energy.py)

For **local** tests the conditional bound also controls growing boxes at fixed spacing. Let \(V\) be the number of sites of a periodic box, \(A_z\) its vector of rows, and use the same finitely supported row weights \(y_z\) about each site \(x\). Set \(b_x=\sum_z y_z^t A_{x+z}\) and \(Y=\sum_z\|y_z\|_2\). For the same clock measurement at all sites, write \(m_{xj}\) for the conditional residual. The triangle inequality applied to the Hilbert-space-valued sequences \(x\mapsto A_{x+z}\psi\) gives
\[
 \frac1V\sum_{x,j}p_j|m_{xj}|^2
 \ \le\ \frac{2}{V}\sum_x\|b_x\psi\|^2
 \ \le\ \frac{2Y^2}{\Gamma R^2}\,\frac{\langle H\rangle}{V}.
\]
For translation-invariant states the same bound holds at any fixed site for any separate clock measurement, since the unconditioned norm \(\|b_x\psi\|\) is site-independent. This version only requires a bounded *energy density*. It includes the compact linear flat-slicing test: the lattice symmetric gradient of the discrete gradient of a compact lapse profile lies in the adjoint of the divergence rows with local weights. This choice tests the longitudinal curvature direction directly. Taking a continuum spacing limit or letting the aperture grow requires tracking \(Y\). The estimate constrains the spin component of the readout when it is a physical length. An unchanged invariant length under a pure gauge change is consistent with it. [Conditional three-cell clock and its finite-spin rod](FIVE_BOND_RELATIONAL_GROUND.md) · [Closed clock pulse measured by a propagating wave](REDUCED_WAVE_REFOLIATION.md)
