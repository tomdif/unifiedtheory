# Independent local clocks for the two interacting shear polarizations

Use the hyperbolic shape metric \(dP^2+e^{2P}dQ^2\), the invariant measure, and the measured bond energy \(V(d)=J(\cosh d-1)\) from the unpolarized transfer model. Here \(d\) is unit-curvature hyperbolic distance, \(J>0\), and one site's kinetic generator is \(-A\Delta_{\mathbb H^2}\), \(A=\hbar^2/(2I)>0\). Assign half of each bond energy to each of its two ends. The discussion holds at finite spatial site count, fixed nonzero \(\hbar\), and equal positive local inertia. It uses the continuous shape Hilbert space of the transfer limit. [Transfer and classical clock construction, §41](TENSOR_PACKET_SELF_GRAVITY.md)

There are two physical choices of shape space. Marked torus cycles retain the whole hyperbolic plane. If large changes of the two Killing cycles are gauge, the group \(\Gamma=PSL(2,\mathbb Z)\) identifies all site shapes simultaneously. The latter Hilbert space is \(L^2(\Gamma\backslash(\mathbb H^2)^n)\) with the diagonal action. Gauging separate modular transformations at each site would change the measured neighbor distance. Discrete stabilizers on the diagonal quotient have zero volume and do not affect the integrals below.

## Two cells have a common interacting ground under the modular identification

For one bond the sum and its two local terms are
\[
 H=-A(\Delta_1+\Delta_2)+V(d_{12}),\qquad
 h_i=-A\Delta_i+\tfrac12 V(d_{12}).
\]
Let \(f>0\) be the lowest radial eigenfunction of
\[
 -2A(\partial_d^2+\coth d\,\partial_d)+J(\cosh d-1),\qquad
 d\mu=\sinh d\,dd ,
\]
regular at \(d=0\). Its eigenvalue \(E\) is simple; the confining potential gives compact resolvent for the centered hyperbolic oscillator. This radial ground is also the lowest mode on the full plane, since taking the rotation average of the unique positive ground preserves it. Both local operators satisfy \(h_if(d_{12})=E f(d_{12})/2\). On the diagonal quotient the lift is normalizable: one site ranges over a fundamental modular domain of area \(\pi/3\), and the other supplies exactly the finite relative radial norm times \(2\pi\). For smooth compact tests the ground-state transform gives
\[
 \langle\Psi,(h_i-E/2)\Psi\rangle
   =A\int f^2\,|\nabla_i(\Psi/f)|^2 .
\]
Closure gives the same bound on the quadratic-form domain. Thus \(f\) is an actual common ground for both local terms and every positive weighting of them. Equality for both terms forces \(\Psi/f\) constant on the connected configuration space. On the marked space the invariant lift has infinite norm. More generally the strictly positive Schrödinger heat kernel would make any genuine lowest eigenstate unique and positive, hence invariant under all diagonal hyperbolic isometries. No such normalizable lowest state exists on the marked two-site space.

The individual site marginal of this normalized modular ground is exactly uniform in hyperbolic area, independently of \(A,J\). In the usual fundamental domain \(z=x+iy\), the squared shortest cycle length at unit torus area is \(1/y\). For \(0<\epsilon\le1\), integrating the cusp gives
\[
 \mathbb P(\ell_{\min}^2<\epsilon)
 =\frac{3}{\pi}\int_{-1/2}^{1/2} dx\int_{1/\epsilon}^{\infty}
      \frac{dy}{y^2}=\frac{3\epsilon}{\pi}.
\]
The inverse squared shortest length has infinite mean. Even strong relative alignment of the two sites does not localize their common vacuum at a particular torus shape.

## A clock with two distinct neighboring cells has continuous spectrum

On an open chain or simple periodic ring, an interior local energy is
\[
 h_i=-A\Delta_i+\frac J2\,[\cosh d(q_i,q_{i-1})+\cosh d(q_i,q_{i+1})-2].
\]
Use the unit future hyperboloid in \(\mathbb R^{1,2}\), where \(\cosh d(q,p)=-q\cdot p\). At fixed neighbor shapes their sum is \(zQ=q_{i-1}+q_{i+1}\), with \(Q\) a unit future vector and \(z=2\cosh[d(q_{i-1},q_{i+1})/2]\). The conditional operator on site \(i\) is therefore exactly
\[
 h(z,Q)=-A\Delta+\tfrac J2[z\cosh d(q,Q)-2].
\]
An isometry removes \(Q\) from its eigenvalues \(E_n(z)\). These eigenvalues are discrete with finite multiplicities. Their ordered values obey
\[
 E_n(z_2)-E_n(z_1)\ge (J/2)(z_2-z_1),\qquad z_2>z_1,
\]
by the variational principle. The inverse of each eigenvalue branch on its range is thus Lipschitz. Holding one neighbor fixed, the other has radial measure \(\sinh d\,dd=z\,dz\). On the diagonal quotient use the first neighbor as the representative in the modular fundamental domain; the second neighbor still ranges over the whole plane.

The spectral projection of \(h_i\) onto any Lebesgue-null set vanishes. Indeed for each \(n\) its inverse image under \(E_n(z)\) is \(z\)-null, the union over \(n\) is countable, and the conditional spectral resolution gives the result by integration. In particular \(h_i\) has **purely absolutely continuous spectrum** on either configuration space. Consequently no normalizable state is preserved up to phase by all single-site clock times. For every normalized \(\Psi\), the return \(\langle\Psi,e^{-it h_i/\hbar}\Psi\rangle\) tends to zero as \(|t|\to\infty\). The conclusion concerns independence with the other site clocks held fixed, using this physical division of the bond energy. It does not forbid unitary evolution or a ground state for the sum of all site generators.

A finite-time example uses conditional centered ground states with \(z\) in an interval and an energy density uniform from \(E_0(z_1)\) to \(E_0(z_2)\). Choose the \(z\)-probability proportional to \(E'_0(z)\,dz\), which is well-defined by the simple confining ground; the remaining center and angle coordinates can have any normalized envelope. The return vanishes for the first time at \(2\pi\hbar/[E_0(z_2)-E_0(z_1)]\). Quantitatively the form bound
\[
 h_i-E_0(2)\ \ge\ J[\cosh(d(q_{i-1},q_{i+1})/2)-1]
 \ \ge\ (J/8)\,d(q_{i-1},q_{i+1})^2
\]
shows the neighbor coincidence enforced as the bottom of this local clock spectrum is approached.

## Endpoint clocks determine a nonzero noise floor at the middle

In a three-site open chain, minimizing the two endpoint clocks forces the state to have the form \(\Psi=f(d_{12})f(d_{23})g(q_2)\) by the uniqueness of each centered endpoint oscillator. Write \(u_j=\nabla_2\log f(d_{2j})\), \(j=1,3\). On such a smooth state the middle energy has the local ratio
\[
 h_2\Psi/\Psi
 = E-A\,\Delta g/g-2A\,(\nabla g/g)\cdot(u_1+u_3)-2A\,u_1\cdot u_3.
\]
The conditionally independent endpoint directions are uniform on the circle; each radial coordinate has law proportional to \(f^2\sinh d\,dd\). The last term is orthogonal to the constant and both single-leg angular terms. As the mean squared cosine between two such directions is \(1/2\),
\[
 \operatorname{Var}_{\Psi} h_2\ge 2\langle T_{\rm end}\rangle^2,\qquad
 \langle T_{\rm end}\rangle
 = A\frac{\int |f'|^2\sinh d\,dd}{\int f^2\sinh d\,dd}>0 .
\]
Constant \(g\) on the modular-center quotient attains equality. The formula holds for normalized endpoint-minimizing states with finite second moment; it requires no assumption that the scalar clock or shear expectation values are classical.

Adding the configuration potential \(2A\,u_1\cdot u_3\) to the middle term cancels this irreducible angular term. This changes the Hamiltonian. On a full chain, making the product of pair ground functions a common ground by using their logarithmic gradients has a measurable dynamical price. In a flat tangent plane the pair function is Gaussian \(f(\delta q)\propto e^{-\alpha|\delta q|^2/2}\), \(\alpha=\sqrt{J/(4A)}\). The annihilating derivative becomes \(\partial_i+\alpha (Lq)_i\) with nearest-neighbor graph Laplacian \(L\). Its squared positive parent has stiffness proportional to \(L^2\). At small wave number its frequency is proportional to \(4\sin^2(k/2)\); the measured original spring gives frequency proportional to \(2|\sin(k/2)|\). This test covers that explicit local common-ground repair. Different realizations of the quantum constraint require their own dispersion and clock checks.

## A one-loop polarization contribution to the stiffness

Take the measured lattice Hamiltonian with \(A=\hbar^2/(2Ia)\) and \(J=I/a\), so the wave speed is one. Use a segment with pinned geodesic endpoints; the mean configuration \(P_j=vja\) lies on a target geodesic. In Fermi coordinates \(p,q\) along and transverse to that geodesic,
\[
 \cosh d_{ij}=\cosh q_i\cosh q_j\cosh(p_i-p_j)-\sinh q_i\sinh q_j .
\]
At quadratic order in covariant fluctuations the two Dirichlet frequencies satisfy
\[
 \omega_\parallel^2=\cosh(av)\widehat k^2,\qquad
 \omega_\perp^2=\widehat k^2+m_a^2,\qquad
 \widehat k=\frac2a\sin(ka/2),\quad
 m_a=\frac2a\sinh(av/2).
\]
The transverse mass is positive because geodesics of the negatively curved target separate. The shape-gradient dependent zero-point shift of that polarization per length has ultraviolet term
\[
 \frac{\hbar}{2L}\sum_{k>0}
 \frac{m_a^2}{\sqrt{\widehat k^2+m_a^2}+\widehat k}
 =\frac{\hbar v^2}{4\pi}\log(L/a)+O(1).
\]
Here \(k=\pi m/L\), \(1\le m<L/a\). The coefficient follows by summing \(1/k\) between a fixed infrared scale and the inverse spacing; replacing \(k\) by the lattice sine affects the finite part. The longitudinal contribution from the prefactor \(\sqrt{\cosh(av)}-1\) is finite and tends to \(\hbar v^2/(2\pi)\) for this particular bond. Thus quantizing the second polarization adds \(\hbar\log(\Lambda/\mu)/(2\pi)\) to the low-energy stiffness relative to the bare action coefficient \(I\), in a weak-coupling shell where \(\hbar\log(\Lambda/\mu)\ll I\). The intrinsically polarized one-dimensional target lacks the transverse contribution. This is the two-dimensional sigma-model Ricci correction in the unit-hyperbolic normalization. [Friedan](https://doi.org/10.1103/PhysRevLett.45.1057)

For a slowly varying positive prescribed area with classical stiffness \(I(\rho)=\rho/\kappa^2\), this local additive shift at different fixed \(\rho\)'s cannot be absorbed by a single change of \(\kappa\) while retaining an independently measured area. Derivatives of the area, its own quantization, and renormalization of the geometric clock insertion require additional analysis. Perturbative two-Killing reductions that allow a running area-dependent conformal factor are relevant to that problem. [Niedermaier](https://arxiv.org/abs/hep-th/0207143)

For \(\hbar=1,A=0.5,J=1.2\), the radial finite-volume eigenvalue is \(2.02077836\), the minimum middle standard deviation is \(0.87379834\), and conditional ground energies at \(z=2.15,3.05\) give a return zero at \(t=8.28431\). The check forms the radial operator in \(x=\cosh d\), where its derivative part is \(-2A\partial_x[(x^2-1)\partial_x]\). It separately compares middle-site angular finite differences, a Hellmann–Feynman kinetic expectation and the Dirichlet lattice mode sum. The last cutoff doubling gives \(1.0001381\) times the predicted logarithmic slope. [Reproducible checks](scripts/tensor_quantum_hyperbolic_shears.py)

## Which quantum stress gives an endpoint-independent clock?

Use Lorentzian signature \((-+)\) and write \(\mathcal E=T_{tt}\), \(\mathcal P=T_{tx}\), \(p=T_{xx}\), \(\Theta=p-\mathcal E\). When the prescribed area depends only on \(t\), spatial translations have no area-source forcing. The renormalized momentum Ward identity on the flat base, understood between separated insertions in a diffeomorphism-preserving scheme, is
\[
 \partial_t\mathcal P=\partial_x p.
\]
Consequently \(p\,dt+\mathcal P\,dx\) is closed, while the classical energy clock \(\mathcal E\,dt+\mathcal P\,dx\) has curl \(\partial_x\Theta\,dt\wedge dx\). The pressure reading is a direct consequence of the momentum identity, independent of any assumption that the two shape fields are free. On a periodic base a global primitive still requires vanishing integrated spatial flux. Operator products or exponentials of clock integrals need their own regularization and ordering; the Ward identity alone controls the linear reading.

The trace difference has a finite-volume check. Hold the endpoint strain \(\chi=vL\) fixed as the segment length changes at common cutoff \(a\). The subtracted one-loop ground energy has the form
\[
 \Delta E(L)=\frac{\hbar\chi^2}{4\pi L}\log(L/a)+F(\chi)/L+o(1/L)
\]
at fixed \(\chi,L\) as \(a\to0\). The length derivative defines the pressure at fixed endpoint data. Thus the averaged \(p-\Delta E/L\) is \(-\hbar v^2/(4\pi)\) in the limit. Finite stiffness and the shape-gradient dependent finite-size term cancel from this observable. Length doubling in the native lattice spectra gives \(1.00000006\) times this trace after linear cutoff extrapolation.

Locally the one-loop target-dependent trace on a smooth on-shell background is \(-\hbar(\|q_x\|^2-\|q_t\|^2)/(4\pi)\) in these conventions. The constant-strain check fixes the sign. This uses the covariant target, its full isometry symmetry, and no additional target-dependent stress improvement. The two-derivative target counterterm is proportional to its Ricci tensor. For a prescribed time-only area, terms depending solely on the area have zero spatial derivative, and the full hyperbolic isometry group has no invariant target one-form for a mixed area-shape derivative. On the diagonal modular quotient the formula refers to the same local covariant transfer, without adding functions specific to that quotient.

For example take the areal wave \(P(t,x)=bJ_0(kt)\cos(kx),\,Q=0\), on \(t>0\). The classical background is polarized, and the transverse fluctuation is quantized. For the rectangle with spatial endpoints \(0,\pi/(2k)\) the target contribution to the energy-clock loop, oriented by \(dt\wedge dx\), is
\[
 -\frac{\hbar b^2 k^2}{4\pi}
    \int_{t_1}^{t_2} [J_0(kt)^2+J_1(kt)^2]\,dt .
\]
It is strictly nonzero. With \(\hbar=1,b=.7,k=.8,(t_1,t_2)=(.8,2.4)\) it is \(-0.026454161\), in stress units before the classical conversion factor \(2\kappa^2\) to the geometric clock primitive. Using the pressure absorbs the curl. Establishing a physical clock coupled to this pressure in the microscopic vacuum, together with the remaining quantum constraints, is an additional dynamical requirement.

The target part of this pressure correction has a separate microscopic measurement. At fixed canonical momentum and shape, \(\mathcal H=\|\pi\|^2/(2I)+(I/2)\|q_x\|^2\), so \(\partial_I\mathcal H=(\|q_x\|^2-\|q_t\|^2)/2\) on the classical trajectory. At finite mesh the specified terms obey the exact same control derivative \(\partial_I h_i=(V_i-T_i)/I\), with \(V_i\) the half-share potential. For \(I=\rho/\kappa^2\), the force \(F_\rho=-\partial_\rho\mathcal H\) is measured by varying the native area control at fixed phase-space coordinates, or by differentiating the stationary phase of the controlled Hamiltonian. Thus the one-loop target contribution to the pressure port is
\[
 p=\mathcal E-\frac{\hbar}{2\pi}\partial_I\mathcal H
    =\mathcal E+\frac{\hbar\kappa^2}{2\pi}F_\rho
    +O(\hbar^2)
\]
up to terms depending only on the prescribed area. The control derivative on the right is needed to leading classical order with the same normalization; higher orders require renormalized composite operators. For the static strain test, the actual classical bond energy density is \(I[\cosh(av)-1]/a^2\). Its finite-difference inertia response gives the pressure correction seen independently under length doubling. This identifies a measurable correction for a clock built to read both ports; it does not establish that a clock coupled only to unmodified local energy implements it.
