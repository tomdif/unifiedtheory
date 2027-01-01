# A vacuum curvature force scatters a quantum anisotropy

On a compact Bianchi II space the occupied fermion vacuum supplies a negative spatial curvature energy that changes the direction of a wave in the space of homogeneous metrics. The scalar clock, the homogeneous kinetic energy, the diagonal metric ansatz, and the normalization of the detector are inputs. Bianchi II reflection is a known quantum cosmology result. Here it provides a test with independent microscopic and continuum calculations. [Quantum theory of the Bianchi II model](https://arxiv.org/abs/1405.7887) · [Moving-geometry vacuum estimate](LIVE_QUANTUM_CURVATURE_CLOCK.md)

## Two independent ways to obtain the potential

Use a marked unit-volume coordinate lattice on the Heisenberg quotient, with spatial metric in invariant one-forms
\[
 q=a_1^2(dx-y\,dz)^2+a_2^2dy^2+a_3^2dz^2,\qquad V=a_1a_2a_3.
\]
The only nonzero orthonormal-frame bracket up to antisymmetry has magnitude \(a_1/(a_2a_3)\). The Koszul formula gives \(R=-a_1^2/(2a_2^2a_3^2)\). In the densitized scalar-clock comparison the detector setting is \(4V\), so the vacuum limit is \(2V^2 R=-a_1^4\). All energies are in the reference units of the [round-universe calculation](CLOSED_UNIVERSE_VACUUM_CLOCK.md).

The full scalar spectrum on this *compact* quotient offers a separate test. It has the modes of the base two-torus and two oscillator branches for central momenta \(\pm2\pi l\), each with levels \((2\pi l/a_1)^2+(2j+1)2\pi l/(a_2a_3)\) and multiplicity \(l\) for \(l\ge1\), \(j\ge0\). At unit detector strength, changing the logarithmic lengths in direction \((1,-1/2,-1/2)\) keeps the volume fixed, so every purely volume-dependent baseline drops out of the force. At lengths \((1.06,0.91,1.19)\) the limiting derivative of \(VR/2\) is \(-1.0998393\). Summing the *dressed* occupied energies at fast masses 12, 24, 48 and 80 gave \(-1.01616,-1.09145,-1.09866,-1.09955\). The separate curvature-preserving shear \((0,1,-1)\) changes the torus winding lengths. Its raw resolvent force fell from \(-7.2693\) at mass 6 to \(-3.91\times10^{-26}\) at 80. This is a finite-range effect sensitive to global geometry. [Scalar spectrum, equations 2.9–2.11](https://arxiv.org/pdf/1806.05156) · [Spectral sums and shear derivatives](scripts/tensor_york_nil_spectral_force.py)

## The physical scalar-clock subspace

Write \(\log a_i=\alpha+\beta_i\), where \((\beta_1,\beta_2,\beta_3)=(\beta_++\sqrt3\beta_-,\beta_+-\sqrt3\beta_-,-2\beta_+)\). Supply the proper-lapse inertia \(6V(-\dot\alpha^2+\dot\beta_+^2+\dot\beta_-^2)/N\) and the scalar inertia \(V\dot\chi^2/(2N)\). Impose the scalar constraint and densitize before quantization. This yields
\[
 p_\chi^2=\Theta=\tfrac1{12}(p_\alpha^2-p_+^2-p_-^2)-e^{4(\alpha+\beta_1)}.
\]
Set \(b=(\beta_++\sqrt3\beta_-)/2,\ y=(-\sqrt3\beta_++\beta_-)/2,\ u=(2\alpha+b)/\sqrt3,\ z=(\alpha+2b)/\sqrt3\). Quantize in the Lebesgue inner product of these three coordinates. Then
\[
 \Theta=\tfrac1{12}(p_u^2-p_y^2-L_z),\qquad L_z=p_z^2+12e^{4\sqrt3 z}.
\]
The three self-adjoint operators in different coordinates strongly commute. Fourier transformation in \(u,y\) and the Kontorovich–Lebedev transformation in \(z\) give eigenfunctions proportional to \(K_{i\nu}(e^{2\sqrt3 z}/\hbar)\), with \(L_z=12\hbar^2\nu^2\). The open wedge \(p_u^2>p_y^2+12\hbar^2\nu^2\) has nonzero spectral measure. Data in it have unitary scalar-time evolution \(\exp[-i\chi\sqrt{\Theta}/\hbar]\). Its threshold has measure zero. The signed constraint on all kinematic data has spectrum of both signs.

This physical sector is reachable by the same microscopic limit. On a fixed Cartesian box in \((u,y,z)\), use independent Dirichlet kinetic energies in the three variables and the actual dressed band at setting \(4V\). Their signed sum is self-adjoint using the product spectral resolution, and the finite fast potential is a bounded self-adjoint perturbation on the box. Smooth Dirichlet product functions form an operator core for the free signed sum, hence also after bounded perturbation. On this core the [band intertwining estimate](LIVE_QUANTUM_CURVATURE_CLOCK.md) tends to zero. Apply the resolvent at \(i\) and use density to get convergence on each encoded vector for both resolvent signs. This argument requires no positivity of the regulated signed sum. The same core argument, now on compactly supported smooth product functions, exhausts the infinite coordinate space by boxes. For the global target these functions are a core by spectral truncation in each component followed by approximation in the component graph norms. Applying continuous positive-energy spectral filters of compact support then gives convergence of the physical evolution, uniformly on compact clock intervals. Such filtered data are dense in the positive sector. This order of limits gives a diagonal regulator for the transition.

## A phase and a momentum that can be checked separately

Since \(\partial\sqrt\Theta/\partial p_z=-p_z/(12\sqrt\Theta)\) in the free asymptotic region, increasing scalar time brings a component with \(p_z=-2\sqrt3\hbar\nu\) toward the wall. The small-argument expansion of the decaying Bessel solution gives its outgoing-to-incoming amplitude
\[
 {\cal R}(\nu)=\frac{\Gamma(-i\nu)}{\Gamma(i\nu)}(2\hbar)^{-2i\nu}.
\]
It has unit modulus and reverses \(p_z\), with \(p_u,p_y\) and the scalar energy fixed. Thus \(\Delta p_\alpha=4\hbar\nu\) and \(\Delta p_b=8\hbar\nu\). Independent backward integration of the differential equation agreed with this complex phase within \(2.3\times10^{-11}\) in three tests. A normalized packet strictly inside the physical wedge at \(\hbar=1\) had \(\langle p_z\rangle=-13.72,0,+13.72\) at clock times \(-14,0,14\), while \(\langle p_b\rangle\) changed from \(-2.5634\) to \(+29.1216\). This describes scattering of one directional distortion of a homogeneous space. [Independent curvature, phase and packet tests](scripts/tensor_york_bianchi_ii_scattering.py)
