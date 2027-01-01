# Closed shear cycles of a Dirac spin doublet

A matter clock that follows each instantaneous Dirac band can eliminate interband excitation while transporting an occupied spin doublet through a measurable rotation. The rotation depends on the particle momentum. Requiring the same clock matrix for unequal masses leaves a positive logarithmically divergent shear inertia, even if the matrix can vary arbitrarily over the Brillouin zone. [Loop evolution, matrix optimization and lattice checks](scripts/tensor_dirac_strain_holonomy.py)

## Two shear directions

At lattice momentum \(p\), set \((X,Y,Z)=\sin p\) and write \(H=\Gamma(d)\), \(P=(1-H/e)/2\), \(e=|d|\). Use four-component Hermitian Clifford matrices. Here \(d=(X,Y,Z,\mu)\), \(\mu=ma\), with an optional fifth component \(W(p)\) for the [orthogonal Wilson term](DIRAC_REGULATOR_REFLECTION.md). The Wilson stencil is held fixed during shear. For two homogeneous strain parameters use the transverse frame \(\exp(-h_1 S_1-h_2 S_2)\), where \(S_1=\operatorname{diag}(1,-1,0)\) and \(S_2=e_x e_y^T+e_y e_x^T\). At zero strain the two vertices have vector parts \(v_1=(-X,Y,0,\ldots)\) and \(v_2=(-Y,-X,0,\ldots)\).

In the rank-two occupied subspace the Berry curvature is
\[
 F_{12}=P[\partial_1P,\partial_2P]P
 =\frac{1}{4e^2}P[\Gamma(v_1),\Gamma(v_2)]P
 =\frac{b}{2e^2}P\alpha_x\alpha_yP,\qquad b=X^2+Y^2 .
\]
Terms parallel to \(H\) drop from the projected commutator. With \(M^2=Z^2+\mu^2+W^2\), the two curvature eigenvalues are \(\pm i b M/(2e^3)\). For example, the two tangent directions have exterior-product magnitude \(bM/e^3\) after projection orthogonally to \(d\) and normalization by \(e\). The expression resembles an ordinary projected spin rotation about \(z\), multiplied by the momentum-dependent gain \(b/e^2\). Along the \(z\) axis the curvature vanishes, while the projected spin rotation can act with full spin-½ strength.

Throughout the planar experiment, \(-i\alpha_x\alpha_y(Z\alpha_z+\mu\beta+W\Gamma_*)/M\) commutes with the Hamiltonian when \(M>0\). The two eigenlines therefore acquire opposite half-solid-angle phases. For \((X,Y,Z,\mu)=(0.7,0.2,0.6,0.4)\), \(W=0\), and a circle \((h_1,h_2)=0.34(\cos t,\sin t)\), direct Schrödinger evolution with exact band transport gives phases \(\pm0.06217287076\) radians after removing the common dynamical phase. This agrees with integrating the solid angle of the offset disk traced by the transverse components of \(d\). The two states together have unit determinant. A filled-band Slater determinant sees zero geometric phase from this loop, while a spin-resolved hole or coherent one-particle probe can distinguish the phases.

Two such planes can give genuinely noncommuting holonomies. For momentum along \(z\), use \(xz\) and \(yz\) symmetric shears together with the traceless diagonal shear \(\operatorname{diag}(-1/2,-1/2,1)\). Their vector vertices are \(-Ze_x,-Ze_y,-Ze_z\). Writing \(M^2=\mu^2+W^2\) in this example, the two curvature matrices obey
\[
 \|[F_{12},F_{23}]\|_{\rm op}=\frac{Z^4 M}{2e^5}.
\]
The component of \(\alpha_z\) tangent to \(d\) has length \(M/e\). On projection the two Clifford bivectors then share one generator and their commutator has twice the product of their coefficients. At \(Z=0.78,\mu=0.39,W=0\) the norm is \(0.14310835\). The checker transports the doublet around two finite squares in both orders. The operator norm of the order difference divided by the fourth power of the side length falls from \(0.147825\) at side \(0.08\) to \(0.143903\) at side \(0.01\).

## Velocity coupling and what one onsite spin clock can do

Set \(\hbar=1\). For a given matter Hamiltonian, exact transitionless transport follows from adding \(\dot h_a A_a^K\) with
\[
 A_a^K=i[\partial_aP,P]=\frac{i[V_a,H]}{4e^2}.
\]
The identity \([A_a^K,P]=i\partial_aP\) also gives a positive quantized clock kinetic energy \(\sum_a(-i\partial_a+A_a^K)^2/(2I)\) that commutes with the moving projector term by term on a smooth common domain. Within that band the induced derivative is the original Berry derivative because \(P A_a^K P=0\). This removes the interband inertia from the explicit control, preserving closed-loop matter transport. The finite-time loop above had final interband leakage \(3.5\times10^{-13}\) in doublet Frobenius norm, compared with \(0.41697\) for the unmodified drive at the same period. The prescribed velocity term or covariant clock kinetic energy changes the microscopic Hamiltonian. Additional within-band terms could change the loop holonomy without reintroducing leakage. [Berry, transitionless quantum driving](https://doi.org/10.1088/1751-8113/42/36/365303)

For a general Hermitian velocity control \(A\), changing to the instantaneous eigenbasis leaves residual interband connection \(P_+(A-A^K)P_-\). At one momentum, the second-order time-even inertia of this coupling is \(\|P_+(A-A^K)P_-\|_{\rm HS}^2/e\) for one four-component Dirac flavor. This is the energy-Hessian convention, twice the quadratic action coefficient. It follows either by a low-frequency expansion in that basis or from the particle-hole gap \(2e\) and second-order perturbation in the strain velocity. It excludes separately added velocity-squared contact operators.

An arbitrary onsite homogeneous spinor matrix can only increase the Brillouin-zone integral of this expression at an isotropic flat frame. Indeed \(A^K\) is purely off-diagonal, and \(\int A^K(p)/e(p)\,d^3p=0\). For a symmetric strain \(S\) the commutator numerator is built from \((-S\sin p)_i(\sin p)_j[\alpha_i,\alpha_j]\) and terms with a single sine times an even mass factor. The latter integrate to zero. Parity and permutations reduce the former to a contraction of symmetric \(S\) with a Clifford commutator. Thus the term linear in any constant \(A\) integrates to zero, leaving the unmodified inertia plus a nonnegative square. The statement holds for the isotropic sine lattice and isotropic orthogonal Wilson stencil. No orientation averaging of the applied control is assumed.

## Exact minimum for a common connection across unequal masses

Now allow an arbitrary one-particle control at each momentum, with the **same spinor matrix for every mass**. Write \(H_i=\rho\Gamma_n+\mu_i\beta\), where \(\rho^2=X^2+Y^2+Z^2+W^2\), \(e_i^2=\rho^2+\mu_i^2\), and \(\Gamma_n\) is the normalized mass-independent part of \(H\). Omit isolated zero momenta when defining \(\Gamma_n\) and take the integrals by limits. Decompose the vertex \(V=v_r\Gamma_n+V_\perp\); for the plus shear \(v_r=(Y^2-X^2)/\rho\). The common rotation \(A_{\rm rot}=i V_\perp\Gamma_n/(2\rho)\) transports \(\Gamma_n\) and commutes with \(\beta\). After its removal, flavor \(i\) requires the purely off-diagonal control
\[
 a_iJ,\qquad J=i\Gamma_n\beta,\qquad a_i=\frac{\mu_i v_r}{2e_i^2}.
\]
For any common matrix write \(A-A_{\rm rot}=sJ+B\) with \(\operatorname{tr}(BJ)=0\). Since \(J\) is off-diagonal for every flavor and \(J^2=1\), the real Hilbert-Schmidt cross term with \(B\) vanishes for each flavor separately. Let \(n_i\) denote the number of ordinary Dirac copies at mass \(m_i\). Minimizing the remaining squares gives an **attained** minimum per momentum
\[
 \mathcal I_{\min}(p)=2\sum_i\frac{n_i}{e_i}(a_i-\bar a)^2,\qquad
 \bar a=\frac{\sum_i n_i a_i/e_i}{\sum_i n_i/e_i}.
\]
It is attained by \(A=A_{\rm rot}+\bar aJ\). Off-diagonal momentum blocks of a common one-particle matrix on a finite periodic laboratory can only contribute additional nonnegative excitation weights. The undeformed homogeneous strain vertex is diagonal in momentum. The bound therefore applies even before imposing translation invariance on that finite matrix. A transformation of an unbounded continuum coordinate system that simultaneously moves the laboratory and its momentum labels is a different comparison.

Restoring physical volume and frequency, near a light cone \(\mu_i=a m_i\), \(v_r=r(n_y^2-n_x^2)+O(r^3)\). If \(\bar m=\sum_i n_i m_i/\sum_i n_i\), radial integration gives
\[
 \mathcal I^{\rm phys}_{\min}=
 \frac{N_{\rm cone}}{15\pi^2}\sum_i n_i(m_i-\bar m)^2
 \ln\frac1{a m_{\rm ref}}+O(1)
\]
for fixed positive masses and any fixed reference mass. The angular average of \((n_y^2-n_x^2)^2\) is \(4/15\). In the annulus \(r\gg a\) the next mass-dependent term in the physical integrand is \(O(a^2/r^5)\), with bounded radial integral from \(r\sim a\). The core of radius \(O(a)\) also contributes a bounded term. The leading quadratic divergence can therefore be cancelled by an unrestricted common momentum-dependent connection. Unequal fermionic masses leave a positive logarithm. In the eight-cone test with masses \((1,2,4)\) and multiplicities \((2,3,1)\), halving the spacing to \(0.0025\) gave logarithmic slope \(0.3250164\), against predicted \(0.3242278\). The script also minimizes directly over all sixteen Hermitian matrix directions at one momentum.

A common formula evaluated separately on each species' own Hamiltonian can implement \(A^K_i\). It is a mass-aware control. Its denominator \(e_i^2\) generally makes it extended in real space. The lower bound above concerns a single mass-independent matrix and the fermionic part of the [positive vacuum construction](DIRAC_SQUARED_OSCILLATOR_VACUUM.md). Separate oscillator squeezing, an independent dynamical selection of the connection, and a metric time scale need their own mechanisms.
