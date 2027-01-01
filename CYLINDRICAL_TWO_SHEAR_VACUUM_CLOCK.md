# Reading a gravitational-wave collision with Gaussian swaps

The overlap of two Gaussian oscillator vacua supplies both a dynamics for two transverse strains and a local measurement of their energy flow. With an areal radial lattice and a specified massive probe, this gives every vacuum Ricci equation in the classical cylindrical sector with two commuting spacelike symmetries and orthogonal two-surfaces. A flat-space experiment fixes the sign and gain of the flux measurement. The existing construction in §125 already recovers this sector using a spatial energy integral and a dual axial charge. The measurement here uses the same transverse shape as the material rods and reads both polarizations by two elementary exchanges. [Previous construction](TENSOR_PACKET_SELF_GRAVITY.md#125-two-independent-polarizations-and-an-axial-twist-from-the-vacuum-current) · [Classical cylindrical collision equations](https://doi.org/10.1103/PhysRevD.32.3101)

## Shape and its microscopic time evolution

Let \(S\) be a positive real symmetric \(2\times2\) matrix of determinant one. The two-dimensional oscillator in its normalized real ground state with precision \(S\) has probability of overlap
\[
 |\langle\psi_S,\psi_T\rangle|^2=4/\det(S+T)=\operatorname{sech}^2(d/2),
 \qquad \cosh d=\tfrac12\operatorname{tr}(S^{-1}T).
\]
The distance has metric \(g_{\mathbb H}(dS,dS)=\tfrac12\operatorname{tr}[(S^{-1}dS)^2]\). Sew independent local vacua in Euclidean time using the positive Gram kernel \((N-1)\operatorname{sech}^{2N}(d/2)/(4\pi)\) with invariant hyperbolic area, \(N>1\). Each radial bond has positive energy proportional to \(\cosh d-1\). Replicate sites proportionally to annular radius and use the mean count on each bond. The time refinement at fixed mesh gives a positive rotor Hamiltonian with kinetic operator \(-\sum_j\Delta_{\mathbb H,j}/(2w_j)\) and bond potentials \(c_{j,j+1}(\cosh d-1)\). In units of the measured wave speed, \(w_j=\rho_j h,\ c_{j,j+1}=\rho_{j+1/2}/h\), up to a common classical inertia scaling in the Lagrangian. The integer counts and transfer rates are part of the apparatus. [Gaussian transfer and heat-kernel estimate](TENSOR_PACKET_SELF_GRAVITY.md#41-time-evolution-from-vacuum-overlaps-and-a-clock-measurement-for-planar-waves)

Put \(P_a=S^{-1}\partial_a S\). The smooth principal dynamics of this chain obeys
\[
 \partial_t(\rho P_t)-\partial_\rho(\rho P_\rho)=0 .
\]
Indeed the limiting action is proportional to \(\int\rho(\|S_t\|^2_{\mathbb H}-\|S_\rho\|^2_{\mathbb H})\,dt\,d\rho\). The independent two-fiber vacuum determinant has the same two-derivative shape term. It treats the shape as an external field and uses a continuous transverse momentum density. The rotor transfer specifies an actual dynamics for it. [Induced vacuum shear stiffness](TWO_FIBER_VACUUM_SHEAR.md)

One can justify the radial continuum step for the **classical** lattice Hamiltonian on a closed subannulus with matching endpoint data. Embed the hyperbolic plane as \(X\cdot X=-1\) in Minkowski three-space with \(X^0>0\). Let \(L_hX_j=\sum_{k\sim j}c_{jk}(X_k-X_j)/w_j\). The constrained lattice equation is
\[
 \ddot X_j=L_hX_j+X_j\big(\dot X_j\cdot\dot X_j+X_j\cdot L_h X_j\big),
 \qquad X_j\cdot L_h X_j=-\sum_{k\sim j}c_{jk}(X_k-X_j)^2/(2w_j).
\]
Here the square denotes the ambient Lorentz form. On any fixed time interval where the reference solution is smooth with bounded derivatives, its sampled equation has residual \(O(h^2)\) by centered Taylor expansion. In a bounded neighborhood of the reference values, first spatial differences and velocities, the displayed nonlinear term is Lipschitz in these lattice variables with a mesh-independent constant. For the error from matching initial samples take the sum of the positive Euclidean component energies of the velocity, forward difference and position, weighted respectively by \(w_j,\ h^2 c_{j,j+1},\ w_j\). Summation by parts cancels \(L_h\), and Cauchy–Schwarz gives \(\dot{\mathcal E}\le C\mathcal E+C h^4\). Thus \(\sqrt{\mathcal E}\le C_T h^2\). The one-dimensional bound from weighted square norm to supremum costs at most \(C h^{-1/2}\). This closes the bounded-neighborhood assumption by continuity. The estimate is local in time and uses \(\inf\rho>0\).

## A clock assembled from swaps

At each tick of length \(h\), compare fresh independent pure markers from the two ends of each of the left and right null links. Use the same transverse material frame at both ends. For each pair the unitary exchange \(W\) has antisymmetric projector \(D=(1-W)/2\), with probability \(p=(1-\operatorname{sech}^2(d/2))/2\). For a null link with tangent \(\partial_t\pm\partial_\rho\),
\[
 p_\pm=\tfrac{h^2}{8}\|S_t\pm S_\rho\|_{\mathbb H}^2+O(h^3).
\]
Give the two comparisons opposite signs. With \(j=\rho/h\) radial cells and \(s\) marker pairs per orientation, an interferometer applies a phase \(\exp(\pm i j D/s)\) to each pair relative to a blank arm. A closed canonical displacement square with both sides \(\sqrt{j/s}\,D\) implements this exactly since \(D^2=D\). The finite coherence per tick is
\[
 (1-p_++p_+e^{ij/s})^s(1-p_-+p_-e^{-ij/s})^s .
\]
For smooth histories and bounded radii the unwrapped mean phase is \(j(p_+-p_-)\). The summed phase variance on a fixed time interval is \(O(1/(sh))\). Thus with \(sh\to\infty\) the visibility tends to one and the accumulated phase \(\Omega\) obeys
\[
 \Omega_t=F,\qquad F=\tfrac{\rho}{4}\operatorname{tr}(P_tP_\rho).
\]
The relay can center each pair around the receiver and deliver both readings with the same delay. The leading local rate is unchanged. Independent physical repetitions, pure markers, oriented loops and a common screen frame are explicit assumptions. Spatially varying purity or an unmeasured relative frame changes the observed overlap.

One can produce these records from a quantum coordinate. The isometry \(V_s f(S)=f(S)\psi_S^{\otimes s}\) emits independent markers conditional on \(S\). Tracing them out multiplies each shape coherence by \(\operatorname{sech}^s(d(S,T)/2)\). With rotor inertia \(M\), the exact kinetic cost per emission is \(s/(4M)\). To see this, differentiate the normalized real marker in \(V_s f\). Its cross term vanishes and its derivative squared is \(s g_{\mathbb H}/4\), of trace \(s/2\) on the two-dimensional target. This gives the cost in the quadratic form of \(-\Delta_{\mathbb H}/(2M)\). A finite-inertia shape superposition therefore pays a quantum cost for increasingly precise, independently released records.

There is a conditional moving semiclassical limit. Suppose at each of \(n\) sample events the freely evolved packets have \(\langle\min(d(S,S_{\rm cl})^4,1)\rangle\le C/M^2\). Project the emitted batch onto the ideal classical records. Its contraction on the source is \(f_j(S)=\operatorname{sech}^s(d(S,S_{\rm cl})/2)\). The bound on the fourth moment gives \(\|(1-f_j)\Psi_j\|\le C's/M\). Telescoping through the source unitaries bounds the joint source-and-record state-vector error by \(O(\sqrt{ns/M})\), using normalization and the real part of the overlap with the ideal joint state. This estimate also holds after marker-only processing. For one stream with \(n=O(1/h)\), \(s\asymp h^{-2}\) and \(M\asymp h^{-4}\) suffice if the packet bound is uniform. The estimate does not provide a mesh-uniform quantum propagation bound for the interacting field. Event counts for an entire spatial array must include every emission.

## Flat calibration and the measured spacetime

Put inertial Minkowski rods in boost and polar coordinates,
\[
 ds^2=-dT^2+dR^2+T^2 dz^2+R^2 d\varphi^2,\qquad T>R>0 .
\]
In reference-length units use \(\rho=TR,\ t=(T^2+R^2)/2\). Then \(S=\mathrm{diag}(e^p,e^{-p})\), \(p=\operatorname{arcosh}(t/\rho)\). The rods give \(\Omega=-\tfrac14\log[4(t^2-\rho^2)]\). Directly, \(\rho p_t p_\rho/2=-t/[2(t^2-\rho^2)]=\Omega_t\). This fixes the overall orientation and multiplier of the invariant quadratic flux by a flat experiment. Equality at all radii also fixes any radius-only gain in that class. Extending the calibration to arbitrary shapes uses the same two-marker circuit. [Finite-copy flat calibration](scripts/tensor_cylindrical_swap_phase.py)

Use a massive probe with local band dispersion
\[
 E_{\rm probe}^2=p_\rho^2+e^{2\Omega}
 \big(m^2+\rho^{-1}p_I(S^{-1})^{IJ}p_J\big).
\]
This can be implemented by anisotropic Dirac hopping and a local rest-energy port on bounded charts. It specifies which clock a material observer reads. The resulting metric is \(ds^2=e^{2\Omega}(-dt^2+d\rho^2)+\rho S_{IJ}dy^Idy^J\). This probe assignment and the common radial signal speed are inputs.

Set \(E_s=\rho\,\operatorname{tr}(P_t^2+P_\rho^2)/8\). The wave equation and the Maurer–Cartan identity imply \((E_s)_t=F_\rho\) and \((E_s)_\rho-F_t=\operatorname{tr}(P_t^2-P_\rho^2)/8\). The Minkowski cylindrical reference carries \(E_{s,0}=1/(4\rho)\). Start with compatible \(\Omega_\rho=E_s-1/(4\rho)\), for example on a previously flat region. The time-local meter preserves this relation exactly. Direct substitution into the three base equations gives
\[
\begin{aligned}
 R_{t\rho}&=\Omega_t/\rho-\operatorname{tr}(P_tP_\rho)/4=0,\\
 R_{tt}+R_{\rho\rho}&=2\Omega_\rho/\rho+1/(2\rho^2)-\operatorname{tr}(P_t^2+P_\rho^2)/4=0,\\
 R_{tt}-R_{\rho\rho}&=2(-\partial_t^2+\partial_\rho^2)\Omega
 -1/(2\rho^2)-\operatorname{tr}(P_t^2-P_\rho^2)/4=0 .
\end{aligned}
\]
Writing \(G=\rho S\), the fiber equation is \(\partial_a(\rho G^{-1}\partial^a G)=0\), which follows from the shape wave equation and \(\Box\rho=0\). The mixed base-fiber components vanish identically. This proves the continuum curvature statement for arbitrary smooth two-polarization data in the stated sector.

For a collision on \(1\le\rho\le7\) the numerical evolution propagates two compact packets and a temporal clock. A second readout integrates the spatial energy density and a third uses the literal finite-copy SWAP coherence. The four-dimensional Ricci calculation differentiates the measured metric. Refinement by two gives a factor close to four for all three residuals. The two-wave cross-polarization differs by \(0.103\) from the sum of the separately propagated pulses. With a 25 percent change of gain on accumulated polarized energy current the spatial and temporal readings disagree by about \(0.122\) at fine mesh. [Interaction and literal clock check](scripts/tensor_cylindrical_two_shear_clock.py)

An independent check works in coordinates where the area gradient can vanish and tests the signed response through fourth order. [Four-corner clock and the Nutku–Halil collision](NULL_RECTANGLE_SWAP_CLOCK.md)
