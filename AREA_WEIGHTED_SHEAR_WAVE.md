# Two acoustic shear waves with a dynamical area

A positive oscillator lattice supports two massless shear polarizations. The same measured area weights their kinetic and spatial responses. At a spatial bond the microscopic weight is the geometric mean of the endpoint areas. The construction uses the two internal oscillator labels of the squeezed-screen spin current and adds canonical oscillator amplitudes for their real profiles. Those amplitudes and their springs are new physical degrees of freedom. The longitudinal clock of general relativity is still missing. [Original finite-spin screen current, §40](TENSOR_PACKET_SELF_GRAVITY.md)

## A local interaction selects the shape

At a spatial site let \(f(y)\) be a real oscillator displacement with two internal coordinates \(y\in\mathbb R^2\); its conjugate is \(\pi(y)\). A finite version retains Hermite labels of total degree through \(D\). Internal operations occur within one spatial site. On a chain of spacing \(a\) use the positive Hamiltonian
\[
H=\sum_x\left[\frac12\|\pi_x\|^2+\frac{c^2}{2a^2}\|f_{x+1}-f_x\|^2
                   +\frac{\Delta^2}{2} W(f_x)\right],
\quad
W(f)=\|L(f\otimes f)\|^2+\|(\mathcal F-\mathcal R_J)f\|^2 .
\]
Here \(L=y\cdot\partial_{y'}-y'\cdot\partial_y\) is the generator exchanging two oscillator samples, \(\mathcal F\) is the unitary Fourier transform with kernel \(e^{-iy\cdot k}/(2\pi)\), and \(\mathcal R_J f(y)=f(Jy)\) rotates by ninety degrees. The finite version evaluates \(L\) in the degree-\(D+1\) output space of each factor so virtual transitions survive at the cutoff. The potential is a quartic plus a quadratic in the actual oscillator displacements. It has no area- or shape-dependent coupling.

For a nonzero smooth real rapidly decreasing profile, \(L(f\otimes f)=0\) implies
\(y\cdot\nabla f(z)=f(z)\,z\cdot\nabla\log|f(y)|\) wherever \(f(y)\ne0\). Choose two linearly independent such \(y\). The resulting two equations imply \(\nabla f(z)=f(z)Bz\) on the entire plane. A nonzero solution is a centered Gaussian with symmetric negative definite \(B\). For its positive precision \(M=-B\), Fourier transformation replaces \(M\) by \(M^{-1}\), and \(J^t M J=(\det M)M^{-1}\). The second square vanishes precisely when \(\det M=1\). On the positive radial branch the complete zero set in this class is
\[
 f=r\psi_M,\qquad
 \psi_M(y)=\pi^{-1/2} e^{-y^t M y/2},\quad r>0,\quad M=M^t>0,\quad\det M=1 .
\]
The scale and shape have independent readings. \(A=\int f^2=r^2\) is positive and \(2\int yy^t f^2/A=M^{-1}\). The negative radial branch gives the same readings. At \(f=0\) the shape is undefined. At finite internal cutoff the isotropic Gaussian and its tangents are exact; the full strained Gaussian family uses the internal oscillator limit.

## Three tangents and a gap to other modes

At \(r\psi_I\), write an internal mode \(v\) of total Hermite degree \(n\). Linearizing the current gives \(rL(v\otimes\psi_I+\psi_I\otimes v)\). The two output terms have bidegrees \((n-1,1)\) and \((1,n-1)\) and each has squared norm \(n\|v\|^2\). Thus for \(n=1\) and \(n\ge3\) the total squared norm is \(2r^2 n\|v\|^2\). For \(n=2\) the two outputs cancel by symmetry of the quadratic Hermite coefficient, and \(n=0\) gives zero. Different input degrees give orthogonal outputs. On degree two, \(\mathcal F=-I\) and \(\mathcal R_J\) is \(+I\) on the trace and \(-I\) on the two traceless shapes. The squared norm from this second term is four on the normalized trace. There are exactly three zero stiffnesses, the radius and the two shapes. Every other squared frequency at zero wave number is at least \(\Delta^2\min(2r^2,4)\).

The untruncated statement is independent of the shape. A volume-preserving real linear change of \(y\) acts unitarily, commutes with simultaneous sample exchange and with \(\mathcal R_J^{-1}\mathcal F\), whose kernel is the planar symplectic Fourier kernel. It maps the isotropic Gaussian to any \(\psi_M\). The normal gap is uniform at fixed \(A>0\); it need not survive \(A\to0\).

## The time and space measurements

Direct Gaussian moments give \(\langle\psi_M,d\psi_M\rangle=0\) and
\[
\|df\|^2=\frac{dA^2}{4A}
+\frac{A}{8}\operatorname{tr}\big[(M^{-1}dM)^2\big].
\]
Indeed \(d\log\psi_M=-y^t(dM)y/2\), the Gaussian covariance is \(M^{-1}/2\), and \(\operatorname{tr}(M^{-1}dM)=0\). Writing \(M_{11}=e^P,\ M_{12}=e^PQ,\ M_{22}=e^{-P}+e^P Q^2\) gives shape metric \(A(dP^2+e^{2P}dQ^2)/4\). The microscopic mass in the momentum term gives this metric for time derivatives. The ordinary neighbor spring gives the same metric times \(c^2\) for smooth spatial derivatives. At constant background the actual linearized equations have two shear poles at \(\omega^2=4c^2\sin^2(ka/2)/a^2\). The third massless pole is the radial field. The other poles have the additional positive on-site frequencies computed above.

The equality holds on a *moving* area background by direct microscopic evolution. At constant \(M_0\), \(f_j(t)=r_j(t)\psi_{M_0}\) is an exact classical solution whenever \(\ddot r_j=c^2\Delta_a r_j\). Restrict to \(r_j>0\). Each shear perturbation has displacement \(r_j s_j\,\partial\psi_{M_0}\). The linearized pin vanishes on this perturbation, and both polarizations obey the exact finite-lattice equation
\[
 \partial_t(r_j^2\dot s_j)=\frac{c^2}{a^2}
       \sum_{k=j\pm1}r_jr_k(s_k-s_j).
\]
This follows by subtracting \(s_j\) times the equation for \(r_j\) from the wave equation for \(r_j s_j\). In the continuum the result is \(\partial_t(A\dot s)=c^2\partial_z(A\partial_z s)\). Both area factors came from the direction of a physical oscillator displacement, with no prescribed counts per time step. In the continuum a further exact classical solution is any smooth one-way profile \(f(t,z)=r(z-ct)\psi_{M(z-ct)}\). This permits finite noncommuting shape changes on the same wave. General crossing profiles at finite \(\Delta\) can excite the normal modes; the pullback metric alone is insufficient to prove exact nonlinear closure for collisions.

## The quantum ground and the gravitational test

For an actual quantum normal-mode limit fix a finite chain, Dirichlet endpoints \(r\psi_I\), \(r>0\), an internal cutoff \(D\ge2\), and use canonical quantization of the real amplitudes. The endpoints select a known uniform classical minimum. The potential is a continuous confining polynomial bounded below by the positive Dirichlet spring form about that minimum. The Schrödinger operator has a unique positive ground wavefunction. In the semiclassical limit its low-lying gaps divided by \(\hbar\) converge to those of the oscillator Hessian above, including the two shear branches at the allowed standing-wave momenta. To see this, translate the minimum and dilate displacements by \(\sqrt{\hbar}\). The rescaled potential converges locally uniformly to its quadratic Hessian and is uniformly bounded below by a positive multiple of squared displacement by the Dirichlet spring. Compactly supported oscillator trials give upper bounds. Oscillator confinement and the kinetic bound give compactness for low-energy states, and lower semicontinuity on expanding balls gives the matching lower bounds. This statement takes the semiclassical limit at fixed regulators. It gives neither a fixed-\(\hbar\) infinite-volume ordered vacuum nor an exact finite-\(\hbar\) absence of mass renormalization. The continuum internal shape formula and the long wavelength limit are separate limits.

The missing sign can be tested on the same fields. The native radial kinetic term is positive. On a pure radial continuum background \(\Box r=0\), so \(\Box A=2[(\partial_t r)^2-c^2(\partial_z r)^2]\), where \(\Box=\partial_t^2-c^2\partial_z^2\). Two counterpropagating radial waves generally give a nonzero area source. The Rosen gravitational sector requires the area itself to be harmonic and pairs it with a longitudinal clock. This model selects positive area weighting and propagating hyperbolic shear while failing the independent area test.

The executable checks the full on-site linearized pin through Hermite degree seven, the independent shear metric on a strained mixed-polarization profile through degree twenty, and evolution of both shears across a nonuniform moving area. The mixed-strain metric error was \(5.4\times10^{-10}\) and the error between the directly propagated lattice shear and the area-weighted equation was \(9.9\times10^{-12}\). [Reproduce the checks](scripts/tensor_area_weighted_shear_wave.py)
