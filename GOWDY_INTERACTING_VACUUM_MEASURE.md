# The interacting two-polarization vacuum with pinned endpoints

At fixed positive stiffness and spatial resolution the native nonlinear chain has a unique normalized ground state if its two endpoints are pinned. There is an exact positive integral representation of its equal-time configuration law. One polarization, conditional on the other in Euclidean spacetime, is Gaussian even at finite strain. The representation controls a spatially smeared shape observable uniformly as the lattice is refined and gives a nonlinear bound on the response to endpoint strain. The endpoint pins and fixed areal reading are part of this result.

Use \(N\) bonds, \(N-1\) mobile shapes in \(\mathbb H^2\), and
\[
 H=-A\sum_i\Delta_{\mathbb H^2,i}
       +J\sum_{\langle ij\rangle}(\cosh d(q_i,q_j)-1),
 \qquad A,J>0 .
\]
In units \(\hbar=1\) the native fixed-inertia scaling is \(A=1/(2Ia),\ J=I/a\). The potential goes to infinity outside compact configuration sets, since a shape at distance \(r\) from the left pin forces some bond to have length at least \(r/N\). Compactness of the local Sobolev embedding and this confinement give compact resolvent. The heat kernel is positivity improving on the connected configuration space, hence the lowest eigenvalue is simple and its wavefunction is strictly positive. A stationary vacuum for each fixed \(I\) and the state produced by real-time changes of \(I\) are distinct constructions. [Native Hamiltonian](QUANTUM_TWO_POLARIZATION_CLOCKS.md).

## An exact reduction for the ground-state law

As Euclidean time step \(\delta\) goes to zero use the invariant one-site transfer kernel
\[
 K_b(q,q')=\frac{b}{2\pi}\exp[-b(\cosh d(q,q')-1)],\qquad b=(2A\delta)^{-1}.
\]
In polar coordinates \(\cosh r-1\) has the normalized exponential distribution of rate \(b\) under one step. Angular averaging in geodesic normal coordinates and \(\mathbb E r^2=2/b+O(b^{-2})\) give derivative \(A\Delta\) on smooth compactly supported tests; higher moments and the exponential tail control the remainder in \(L^2\). Each kernel is a self-adjoint Markov contraction. Multiplying its tensor product on both sides by the half-step bond potential gives the contraction product converging strongly to \(e^{-\beta H}\) by the product formula on the Schrödinger core. The coordinate kernels are nonnegative. Grouping two identical symmetric steps gives a positive Hilbert-space transfer operator if that additional property at finite step is wanted.

For the midpoint law put positive square-integrable cap wavefunctions \(\exp[-\gamma\sum_i(\cosh d(q_i,o)-1)]\), \(\gamma>0\), at both time ends. These are extra bonds to a pinned vertex. Use a finite Euclidean slab, take \(\delta\to0\) first, then send both time ends to infinity. Matrix elements with bounded midpoint insertions converge by strong convergence and the ground-state projection. This construction retains both polarizations. In particular it computes the physical configuration density \(|\Psi_0|^2\) against invariant measure.

Write horospherical coordinates \(P,Q\) with metric \(dP^2+e^{2P}dQ^2\). Choose all pins at \((0,0)\) initially. For every edge of the finite spacetime graph one has the exact identity
\[
 \cosh d_{ij}-1=\cosh(P_i-P_j)-1+
                    \tfrac12 e^{P_i+P_j}(Q_i-Q_j)^2 .
\]
Let \(c_e>0\) be the appropriate temporal, spatial, or cap coefficient and \(w_e=c_e e^{P_i+P_j}\). With Dirichlet boundary values on the pins, the conditional law of all mobile \(Q\)'s is the centered Gaussian of covariance \(L_w^{-1}\), where \(L_w\) is the weighted graph Laplacian restricted to mobile vertices. Integrating the Gaussian and multiplying by the invariant measure \(e^{P_i}dP_i dQ_i\) gives
\[
 S_{\rm eff}(P)=\sum_e c_e[\cosh(P_i-P_j)-1]
        +\tfrac12\log\det L_w-\sum_{i\ \rm mobile}P_i
\]
up to constants. Use \(e^{-S_{\rm eff}}\) for the remaining real integrals. The determinant and its configuration dependence are necessary to reproduce the interacting vacuum. Horospherical Gaussian integration and its convexity properties are established techniques for hyperbolic sigma models. Here they are applied to the native quantum-chain transfer and its midpoint laws. [Spencer and Zirnbauer](https://arxiv.org/abs/math-ph/0410032) · [Niedermaier and Seiler](https://arxiv.org/abs/0711.3756).

## What can be bounded as the spatial regulator is removed

By the rooted matrix-tree formula, \(\det L_w\) is the sum of the products of edge weights over forests connecting every mobile vertex to a pin, with precisely one pin per component. Equivalently, wire all Dirichlet vertices and sum over spanning trees. Its logarithm is a log-sum of exponentials of linear forms in \(P\). Its Hessian is the positive covariance matrix of the mobile vertex degrees of the random rooted forest. The first term of \(S_{\rm eff}\) has Hessian \(L_{c\cosh(\Delta P)}\). Thus the full Hessian is bounded below by the constant positive Dirichlet Laplacian \(L_c\). This includes all orders of the shape interaction on the graph.

For any real source \(f\), Brascamp–Lieb applied after linear tilting gives \(\mathrm{Var}_{s f}(f\cdot P)\le f^tL_c^{-1}f\). Integrating in the tilting parameter gives the centered exponential bound with exponent \(s^2 f^tL_c^{-1}f/2\). The comparison covariance is precisely that of the free real harmonic chain discretized on the same time slab, with the same Gaussian comparison pins and caps. Its continuous-time infinite-slab midpoint covariance can be evaluated mode by mode. Each spatial eigenvalue \(\lambda\) of the dimensionless Dirichlet chain Laplacian \(L_D\) gives the oscillator \(-A\partial_x^2+J\lambda x^2/2\) and variance \(\sqrt{A/(2J\lambda)}\). Thus in the exact interacting ground state
\[
 \log\left\langle e^{s f^t(P-\langle P\rangle)}\right\rangle
 \le \frac{s^2}{2}\sqrt{\frac A{2J}}\,f^tL_D^{-1/2}f .
\]
For passing the inequality to a limiting midpoint law, bounded-test convergence gives tightness at each fixed spatial regulator. Tightness and a uniform centered sub-Gaussian bound also bound the means along the approximation and give uniform integrability at each fixed tilt. The comparison variances converge by the elementary oscillator limit described above.

The coincident pins are invariant under target rotations about \(o\). For a shape at distance \(r\), the directional coordinate \(P_\theta\) obeys \(e^{P_\theta}=\cosh r+\sinh r\cos\theta\) up to the angular origin. The angular average of its reciprocal is one. Rotation invariance therefore gives \(\langle e^{-P_i}\rangle=1\) and the explicit single-site mean bound \(0\le\langle P_i\rangle\le\sqrt{A/(2J)}(L_D^{-1/2})_{ii}/2\). The point variance bound can grow logarithmically with refinement in the middle of a fixed segment.

On a segment of length \(L=Na\), reconstruct the centered field by its discrete sine coefficients \(a\sum_j\sqrt{2/L}\sin(\pi m j/N)(P_j-\langle P_j\rangle)\) and set higher coefficients to zero. At the native scaling the variance is at most \(a/[4I\sin(\pi m/(2N))]\le L/(4I m)\). For every \(s>0\) the expected squared \(H^{-s/2}\) norm is therefore uniformly bounded. Compact embedding into \(H^{-s}\) gives tightness, hence subsequential distributional limits of the centered equal-time shape field. The same proof gives joint tightness for any fixed finite set of target directions. These upper bounds leave open uniqueness and nontriviality of the spatial continuum limit, reconstruction of nonlinear metric products, and whether the unpinned quantum clock selects it.

## Euclidean histories and a test for a nontrivial limit

The comparison also applies to sources on several time slices because the positive Hessian is a bound on the full spacetime graph. Take the time-continuum limit and project onto the interacting ground at fixed spatial mesh first. For a centered normalized spatial sine coefficient \(X_m\) the comparison process is the stationary harmonic oscillator of variance \(v_m=a/[4I\sin(\pi m/(2N))]\) and excitation energy \(e_m=2\sin(\pi m/(2N))/a\). Every time increment of \(X_m\) is sub-Gaussian with variance proxy \(2v_m(1-e^{-e_m|h|})\le C\min(1/m,|h|)\). The comparison describes the upper bound; the interacting process itself can be non-Gaussian.

For integer \(r\ge1\), applying the triangle inequality in \(L^r\) to the sum defining the squared increment norm yields
\[
 \big(\mathbb E\|P(t+h)-P(t)\|_{H^{-s}}^{2r}\big)^{1/r}
 \le C_r\sum_{m\ge1}(1+m^2)^{-s}\min(1/m,|h|) .
\]
This is \(O(|h|^\alpha)\) for every \(0<\alpha<\min(2s,1)\). Using large \(r\) in the continuity criterion gives uniform time equicontinuity in probability. Tightness at each time follows from the stronger spatial norm bound above. Therefore the centered shape histories are tight on \(C([-b,b],H^{-s})\) at each finite \(b\) and each \(s>0\); diagonal extraction gives subsequences on all compact time intervals. For finitely many rotated directions take the product path space. Their stationary limiting Euclidean laws retain time-reflection positivity, since the ground-state semigroup has this property for every bounded positive-time cylinder test and the inequality passes to weak limits of bounded continuous tests. No spacetime-rotation invariance or uniqueness of the reconstructed theory follows from this argument.

There is an independent test for whether the limiting field carries excitations. For any real site weights \(f_i\), let \(O=\sum f_i(P_i-\langle P_i\rangle)\) and let \(\mu_{N,f}\) be the spectral measure of \(H-E_0\) in \(O\Psi_0\). The ground-state transform for the original Hamiltonian gives the exact first-moment sum rule
\[
 \int E\,d\mu_{N,f}(E)=A\sum_i f_i^2 .
\]
Indeed the kinetic form of \(O\Psi_0\) after subtracting \(E_0\) integrates \(A\sum_i|\nabla_i O|^2\) against the ground law. A horospherical coordinate has unit gradient everywhere. Truncation extends the argument to the unbounded linear reading, using its finite Gaussian moment bounds. For \(f_i=a f(ia)\), the right side tends to \(\int_0^L f^2dz/(2I)\). A uniform bound that keeps a positive part of this first moment below a fixed finite energy would imply a nonzero limiting equal-time variance, by dividing by that energy. The moment alone cannot do this: the positive measures \((c/N)\delta_N\) have first moment \(c\) and vanishing total mass. This identifies a concrete missing estimate for a nontrivial continuum excitation.

The full two-component measure also yields a lower bound on smooth spacetime fluctuations, a nontrivial continuum scaling window, and a stronger regime with wavefunction fidelity control. [Continuum window and quantum-state bound](GOWDY_INTERACTING_CONTINUUM_WINDOW.md).

## A nonlinear response measurable at the endpoints

Put the left and right pins on the same horocycle at \((0,0)\) and \((0,\eta)\) for the lateral spatial boundary. Their intrinsic distance is \(\chi=2\operatorname{arsinh}(|\eta|/2)\). Keep the caps at the fixed point \(o=(0,0)\). For each fixed \(P\) the conditional Gaussian has new boundary values. Completing its square multiplies the integrated zero-boundary weight by \(\exp[-\eta^2 {\cal C}(P)/2]\). Here \({\cal C}>0\) is the effective electrical conductance from the right pins to the left pins and caps with conductances \(w_e\); it is the minimum of \(\sum_e w_e(\Delta Q)^2\) at unit voltage. The determinant is unchanged under this shift of the boundary values. The ratio of finite-slab partition functions is exactly the Laplace transform of \({\cal C}/2\) in the zero-strain \(P\)-measure.

The negative log ratio is increasing and concave in \(s=\eta^2=2(\cosh\chi-1)\), since its derivatives give half a tilted conductance mean and minus a quarter of a tilted conductance variance. Division by total Euclidean time and the ordered limits give an increasing, concave function of \(s\) for the *full interacting ground-energy cost*. Caps have nonzero overlap with the pinned ground at each strain and do not affect this limiting energy. In particular, where the linear stiffness \(E_N''(0)\) is finite,
\[
 E_N(\chi)-E_N(0)\le E_N''(0)(\cosh\chi-1).
\]
Here the prime is with respect to intrinsic distance. At \(\chi>0\) the differential form of concavity is \(E_N''(\chi)\le\coth(\chi) E_N'(\chi)\) wherever the derivatives exist. This upper bound pairs with a lower bound based on the full native potential and transverse quantum uncertainty. [Nonlinear lower bound and ground spectra](HYPERBOLIC_ENDPOINT_STIFFNESS.md) · [Integral and covariance checks](scripts/tensor_gowdy_interacting_vacuum_measure.py).

There is also an explicit upper bound using only the zero-strain ground. Give site \(i\) its own target isometry \(Q_i\mapsto Q_i+\eta u_i\), with \(u_0=0,u_N=1\). These translations preserve the kinetic energy in the translated trial state. The linear term in the bonds averages to zero by common \(Q\)-reflection symmetry. Minimizing the quadratic cost over the internal displacements gives
\[
 E_N(\chi)-E_N(0)\le
 \frac{J(\cosh\chi-1)}
 {\displaystyle\sum_{i=0}^{N-1}\langle e^{P_i+P_{i+1}}\rangle_0^{-1}} .
\]
Set \(V=\sqrt{A/(2J)}L_D^{-1/2}\), extended by zero at the pins. The Ward mean and concentration bounds imply \(\langle e^{P_i+P_{i+1}}\rangle_0\le\exp(V_{ii}+V_{i+1,i+1}+V_{i,i+1})\). This turns the variational bound into an explicit finite-volume ceiling involving the known bare harmonic chain. The convexity proof used in that estimate is for zero horizontal strain. At nonzero horizontal strain the added term \(\eta^2{\cal C}(P)/2\) need not be convex in \(P\).
