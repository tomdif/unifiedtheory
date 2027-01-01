# The missing second-order clock response in a stationary wave overlap

The single-direction [microscopic plane-wave clock](HARMONIC_CLOCK_PLANE_WAVES.md) gives a nonzero Ricci tensor when two waves overlap. In a region where both incident profiles are stationary in the two Killing coordinates, the required correction has a direct mechanical interpretation. The logarithm of the area of the Killing orbits is, to quadratic order, an Airy stress function for two harmonic screen fields. A local bending sensor can measure this function. Coupling its displacement to the matter clock involves an additional gain.

## Determining the correction

Work locally on a simply connected transverse plane with orthonormal reference coordinates \(x,y\). In null Killing coordinates \(u,v\) set \(\eta=\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)\). The incoming first-order metric in this block has perturbation \(\mathrm{diag}(h,k)\), where \(h(x,y), k(x,y)\) are independently harmonic and of order \(\epsilon\). In the finite harmonic-screen model these can be harmonic quadratics, affine functions and constants; the formulas below also hold on a general harmonic patch. Use the second-order orbit and screen metrics
\[
 G=e^\sigma\eta e^P,\quad P=\eta^{-1}\mathrm{diag}(h,k),\qquad
 g^\perp_{ij}=e^{2w}\delta_{ij},\qquad \sigma,w=O(\epsilon^2).
\]
This is an extension of the one-way null readings. It is a trial for the missing response of the bare two-port Hamiltonian.

For the orbit block the vacuum equations are \(\Delta e^\sigma=0\) and \(\partial_i[e^\sigma e^{-P}\partial_i e^P]=0\) in isothermal screen coordinates. Through second order the second equation follows because \(\Delta P=0\) and \(\partial_i[\partial_iP,P]=0\) with the screen index summed. The transverse Ricci equations through order two are
\[
 0=-\delta_{ij}\Delta w-\partial_i\partial_j\sigma
     -\tfrac14(h_i k_j+k_i h_j),\qquad h_i=\partial_i h,\ \ k_i=\partial_i k .
\]
These follow by differentiating the block metric, or applying the same two-Killing reduction with the Lorentzian signature in the orbit block. Thus one choice, up to the relevant boundary data, is
\[
 w=-hk/8,\qquad
 \partial_i\partial_j\sigma=-\tfrac14(h_i k_j+k_i h_j-\delta_{ij}\nabla h\cdot\nabla k).
\]
All components of Ricci vanish through this order. Neither the original additive matter port nor a simple product of its gains supplies the orbit-area term.

The symmetric traceless tensor on the right is divergence free. In two dimensions these properties make it a compatible Hessian on a simply connected screen. For example write \(h=\operatorname{Re}F(z)\), \(k=\operatorname{Re}G_1(z)\) with \(z=x+iy\). The solution is \(\sigma=\operatorname{Re}J(z)\) with \(J''=-F'G_1'/4\), up to the affine reference data. This is genuinely a spatial integration. For affine \(h=k=\epsilon x\), it requires \(\sigma_{yy}=\epsilon^2/4\). A translation-invariant rule depending only on \(h,k\) and finitely many of their derivatives is independent of \(y\) for that input. Boundary information or another field is essential for this stationary port.

## A local sensor for the required integration

Consider a freely bending screen with displacement \(Y\) and rigidity \(D>0\). At opposite offsets attach two positive scalar layers with boundary data \((h+k)/2\) and \((h-k)/2\). For a definite local positive static model take the energy
\[
 {D\over2}\int|\mathrm{Hess}\,Y|^2\,d^2x+
 {1\over2}\sum_{\pm}\int\sqrt{\det g_\pm}\,g_\pm^{ij}
       \partial_i\psi_\pm\partial_j\psi_\pm\,d^2x,\qquad
 g_\pm=\exp(\pm 2d\,\mathrm{Hess}\,Y),\quad d>0 .
\]
Pin the affine part of \(Y\) to set the height and tilt of the sensor. The exponential makes its constitutive model positive for both signs. To first order in bending, the opposite strain increments coincide with those of two faces of a bent plate. At small incident amplitude the fields minimize ordinary Dirichlet energy and hence are their harmonic boundary extensions to first order. Their first nonconstant force on the bending sensor is order \(\epsilon^2\). For a harmonic field \(\psi\) define its metric stress \(T_{ij}[\psi]=\psi_i\psi_j-\delta_{ij}|\nabla\psi|^2/2\). The energy linear in \(\mathrm{Hess}\,Y\) is \(-d\int(\mathrm{Hess}\,Y):(T_+-T_-)\). Completing the positive bending square at this order gives
\[
 \mathrm{Hess}\,Y={d\over D}(T_+-T_-),\qquad
 T_+-T_-=\tfrac12(h_i k_j+k_i h_j-\delta_{ij}\nabla h\cdot\nabla k).
\]
The Hessian target is compatible, so the minimum of this quadratic response is attained without a residual projection. Since the load is divergence free, it is the moments and tractions at the boundary that distinguish this equilibrium from a rigid screen. On a fixed finite discretization the Hessian stiffness with the affine part pinned and the Dirichlet layer stiffness are both positive at zero amplitude. The nearby equilibrium therefore has this perturbative response; the statement is about that branch.

If the measured orbit-area gain is \(\sigma=-D Y/(2d)\), the bending readout supplies exactly the required nonlocal response. The sensor derives how to perform the integration from a positive energy. The area readout gain, the adjusted block metric, and the local screen factor \(w=-hk/8\) remain prescribed matching conditions. This gives a physical stationary test of a proposed correction. It does not show that a retarded collision in the original Hamiltonian selects that correction.

The executable uses independent harmonic polynomials \(h/\epsilon=x^2-y^2+0.3x,\ k/\epsilon=2xy+0.2x-0.4y\). It minimizes the bending response over quartic displacements with constant and linear modes removed; the force is computed from the two positive layer stresses. A separate connection calculation differentiates the metric and evaluates the full Ricci tensor. At \((0.37,-0.21)\), halving the wave amplitudes gives residual order \(2.0000\) in the direct sum of the incident null metrics and \(3.0000\) with the correction. The measured bending residual is below \(8\times10^{-16}\). [Mechanical and curvature checks](scripts/tensor_collision_stress_plate.py)
