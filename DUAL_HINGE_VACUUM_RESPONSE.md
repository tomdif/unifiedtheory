# A face rotation that reproduces the two-plane Regge response ratio

On a four-dimensional Euclidean cell, a positive harmonic vacuum can produce both exact position independence on a flat cell and the observed splitting of the two insertion-plane responses when the boundary is curved. The measured quantity is the fourth derivative of the ground-state dynamical phase with respect to two boundary-curvature probes and two insertion-position probes. The elementary loops fix the ratio of responses. A positive auxiliary oscillator using the triangle symmetry can supply their common magnitude over the entire family, with one overall calibration. At the next order its exact prediction disagrees with the stationary Regge cell for every positive radius ratio. Deriving the connection, calibrated positions, and full boundary dynamics remains a separate problem. [Regge target](REGGE_STATIONARY_INSERTION.md) · [Length-only spin vacuum test](SPIN_GRAPH_REGGE_RESPONSE.md)

## Positive quantum Hamiltonian with a pinned loop

Give a triangular loop two mobile Euclidean four-component oscillator coordinates, with a common fixed boundary coordinate \(x\) at the start and end. Its Hamiltonian is
\[
 H=\frac{|p_1|^2+|p_2|^2}{2m}
   +\frac k2\sum_{j=0}^{2}|q_{j+1}-U_j q_j|^2,
 \qquad q_0=q_3=x,\quad U_j\in SO(4),\quad k,m>0.
\]
Changing frames at the two mobile sites makes the links ordinary differences and the two endpoints \(x,U^{-1}x\), \(U=U_2U_1U_0\). The mean positions in the ground state interpolate linearly. Translating both oscillators to these means costs a classical spring energy \(k|x-Ux|^2/6\). The remaining quantum Hamiltonian has four frequencies \(\sqrt{k/m}\) and four \(\sqrt{3k/m}\) independent of \(U,x\). Thus
\[
 E_{\rm vac}(U,x)-E_{\rm vac}(\mathbf1,x)=\frac k6|x-Ux|^2 .
\]
This is exact at every \(\hbar\), with no semiclassical or occupation approximation. A flat holonomy makes the energy independent of insertion position. In a stationary ground-state exposure the phase action is \(-T E_{\rm vac}\). This calculation presupposes preparation of that ground state for the specified pinned data.

## Which plane senses the hinge?

Use two orthogonal equilateral triangles \(A,B\) with squared circumradii \(a,b\), and denote their oriented unit plane rotations by \(J_A,J_B\). Choose orientations so that the Euclidean Hodge dual exchanges these two generators. The ordinary Regge holonomy about hinge \(A\) in the coarse filling containing that hinge rotates **plane \(B\)** by its deficit \(\delta_A\). Similarly the ordinary hinge \(B\) rotates plane \(A\). Under a common perturbation \(u\) of the nine cross squared lengths the dihedral slopes are
\[
 \delta_A'=3\sqrt3/b,\qquad \delta_B'=3\sqrt3/a .
\]
For example two normals projected into the plane transverse to \(A\) are represented by the two opposite vertices. Their projected radius squared is \(b+u\) and their inner product is \(-b/2+u\), so \(\delta_A=2\pi-3\arccos[(u-b/2)/(u+b)]\).

For the elementary measurement on hinge \(A\), use the dualized rotation \(U_A=\exp(\delta_A J_A)\). Use \(U_B=\exp(\delta_B J_B)\) on hinge \(B\). Couple a loop of equal stiffness and duration to each, pinned at the same \(x\). Since \(|x-\exp(\delta J_A)x|^2=2(1-\cos\delta)|P_Ax|^2\), the mixed phase derivatives on the two planes are exactly
\[
 -\frac{18Tk}{b^2}\,I_A \quad\hbox{and}\quad -\frac{18Tk}{a^2}\,I_B .
\]
The ratio is \(a^2/b^2\) at every positive radius pair, giving the Regge ratio without adjusting a coefficient from one shape to the next. Ordinary holonomies give \(b^2/a^2\). Indeed, within a common linear combination of ordinary and dual generators \(cJ_{\rm normal}+s{*J_{\rm normal}}\), the ratio is
\[
 \frac{c^2(\delta_B')^2+s^2(\delta_A')^2}
      {c^2(\delta_A')^2+s^2(\delta_B')^2}.
\]
The two rotations act on orthogonal planes. At unequal radii, matching the Regge ratio forces \(c=0\) within this class, with a nonzero sensitivity \(s\).

The actual Regge eigenvalues are \(-81a^2/(a^2+ab+b^2)^2\) and \(-81b^2/(a^2+ab+b^2)^2\). With coordinates and action in common reference units, matching both magnitudes would require
\[
 Tk=\frac92\left[\frac{ab}{a^2+ab+b^2}\right]^2.
\]
It equals \(1/2\) at equal radii and \(18/49\) at \(a=1,b=2\). A constant \(T k\) fails this second test. The shape-dependent value in this expression is inferred from the target. The two pinned loops alone do not generate it.

## Implementation and scope

The dual of a rotation generator is covariant under oriented Euclidean frame changes. It cannot generally be applied link by link as a representation of ordinary vector transport. Under \(\mathfrak{so}(4)=\mathfrak{su}(2)_+\oplus\mathfrak{su}(2)_-\), the dual sends \((X,Y)\) to \((X,-Y)\). This reverses the sign of a bracket in the second summand when applied after taking the bracket, while bracketing two images preserves that sign. There is a covariant elementary-loop implementation. Transport a positive-chirality spin index around the closed loop, a negative-chirality index around the same loop in reverse order and direction, and recombine at the common basepoint. For a Spin(4) loop lift \((U_+,U_-)\), the resulting vector rotation is represented by \((U_+,U_-^{-1})\). The simultaneous central sign of the lift cancels. Near a simple hinge this gives \(\exp(*\log U)\). Requiring inverse transport of the entire negative-chirality path makes this construction an operation on a face. General products of holonomies need a separate composition law.

The two candidate deficits are those of the two different coarse triangulations with the same boundary. In this test each is measurable from its own triangular circuit. A single microscopic geometry that supplies both responses after refinement, derivation of the common gain above, and the Lorentzian dynamics of the corresponding fields remain open. The verifier minimizes the two full vector oscillator potentials with noncommuting intermediate frame changes, checks all vacuum frequencies, measures both ratios at four shapes, and verifies the bracket obstruction. [Direct oscillator and rotation checks](scripts/tensor_dual_hinge_vacuum.py)

## An explicit positive oscillator for the magnitude

Let \(J\) be the two-dimensional real standard representation of an equilateral triangle's cyclic permutation, a rotation by \(120^\circ\). Introduce a pair \(z\) of four-component oscillators, choose a unit direction \(e\) in this internal plane, and give the pair positive kinetic energy and potential
\[
 \frac{\kappa}{2}\left\|a(z-e\otimes x)-bJ(z+e\otimes x)\right\|^2,\qquad \kappa>0.
\]
The within-triangle squared lengths fix \(a,b\). Both stay fixed during the cross-edge perturbation \(u\). Pin the two loops to the transverse readout \(y=e_\perp^Tz/\sqrt3\) instead of directly to \(x\). Put \(D=a^2+ab+b^2\). Since \(J+J^T=-\mathbf1\),
\[
 (a\mathbf1-bJ)^T(a\mathbf1-bJ)=D\mathbf1.
\]
In the flat ground the mean is
\[
 \langle z\rangle_0=
 \frac{(a^2-b^2)\mathbf1+ab(J-J^T)}{D}(e\otimes x),
 \qquad \langle y\rangle_0=(ab/D)x ,
\]
up to the orientation convention for \(e_\perp\). Reversing orientation leaves the energy response invariant. The minimum potential is zero for every \(x\). This removes the otherwise spurious position cost on a flat geometry.

At finite angle the full coupled Hamiltonian is a positive quadratic quantum oscillator. Its Hessian does not depend on \(x\), so all dependence of its ground energy on \(x\) comes from the exact classical minimum. The shape and angle dependence of the zero-point term can be retained without affecting any derivative containing \(x\). On plane \(j\) write \(c_j=k(1-\cos\delta_j)/3\). The loop contributes \(c_j|P_jy|^2\). The static compliance of \(y\) in the auxiliary potential is \(1/(3\kappa D)\) per component. Completing squares therefore gives
\[
 E_{\rm vac}(u,x)-E_{\rm vac}(u,0)
 =\left(\frac{ab}{D}\right)^2
  \sum_{j=A,B} \frac{c_j}{1+2c_j/(3\kappa D)} |P_jx|^2 .
\]
The compliance correction starts at fourth order in the deficit and cannot affect coefficients of \(u^2\) or \(u^3\). With one shape-independent normalization \(Tk=9/2\), both coefficients of \(\partial_x^2\partial_u^2(-TE_{\rm vac})\) are now exactly the Regge values for every \(a,b>0\). This is an existence construction. We chose the loop readout and the coherent difference in the auxiliary potential to test a mechanism suggested by the target. The Regge action enters the comparison. The oscillator energy follows from its specified microscopic Hamiltonian. No uniqueness or microscopic selection of this Hamiltonian is established. [Full oscillator matrix verification](scripts/tensor_dual_hinge_vacuum.py)

## The next derivative falsifies the proposed boundary phase

Keep the microscopic Hamiltonian, the common calibration and the displacement readout fixed. At \(a=1,b=2\), let \(H_j(u)\) be the Cartesian insertion Hessian on plane \(j\). Both constructions have \(H_j(0)=H'_j(0)=0\). The conditional position experiment uses squared radial edge lengths \(s_i=|X_i-x|^2+v_{\sigma(i)}\) relative to the original boundary vertex coordinates, freeing the two heights. This convention fixes what it means to apply the same displacement at different \(u\).

At the centered reference each of the two heights decouples linearly from a Cartesian displacement by triangle symmetry. The centered branch at each small \(u\) is stationary on all six radial edges. Thus the exact Regge position Hessian is the full six-edge Hessian contracted with the Cartesian tangents \(-2X_i\cdot e_j\). Along the stationary branch the squared radial lengths of the two triples are
\[
 \begin{split}
 r_A(u)&=1+u/7+5u^2/343-608u^3/16807+O(u^4),\\
 r_B(u)&=2+4u/7-8u^2/343+718u^3/16807+O(u^4).
 \end{split}
\]
These follow by solving the two stationary equations degree by degree with their invertible flat Hessian. Exact rational evaluation of the full Regge hinge angles and area derivatives then gives the entries below. In the microscopic model the factor \(1+2c_j/(3\kappa D)\) first affects \(H_j\) at \(u^4\). Thus this comparison works for every \(\kappa>0\).

| Observable | Refined Regge cell | Positive oscillator model |
|---|---:|---:|
| \(H_A''(0)\) | \(-81/49\) | \(-81/49\) |
| \(H_B''(0)\) | \(-324/49\) | \(-324/49\) |
| \(H_A'''(0)\) | \(2673/2401\) | \(729/98\) |
| \(H_B'''(0)\) | \(65124/2401\) | \(2916/49\) |
| First derivative of \(\log|H_A/H_B|\) at zero, by continuous extension | \(8/7\) | \(3/2\) |

The last row equals \(H_A'''/(3H_A'')-H_B'''/(3H_B'')\). It is unchanged by any smooth common gain multiplying both responses, or by a reparametrization of \(u\) with derivative one at the flat point. In particular a curvature-dependent exposure time cannot fix this discrepancy. Plane-specific \(u\)-dependent redefinitions of the Cartesian readout could change the answer. That would change the prescribed detector. For a separate smooth orientation-even hinge energy on each plane, any constant quadratic normalization gives the same logarithmic slope, \(\delta_A''/\delta_A'-\delta_B''/\delta_B'=3/a-3/b\), as long as both planes share any additional normalization that varies with \(u\). This explains why modifying one common spring or adjusting the compliance cannot repair the failure. A microscopic dynamics tying the two face responses to the same curved interior remains a distinct possibility. [Exact rational expansion](scripts/tensor_regge_cubic_insertion.py) · [Independent high-precision solves](scripts/tensor_regge_cubic_position_response.py)

A second shape gives an independent sign test. At \(a=1,b=3\) the exact Regge value of \(H_A'''(0)\) is \(-3888/28561\). The calibrated oscillator gives \(+243/169\). The Regge logarithmic ratio slope is \(16/13\), compared with \(2\) for the separate even face energies. Allowing one universal orientation-sensitive face cost proportional to \(\delta^2+s\delta^3+O(\delta^4)\), with the same sign convention for both deficits, adds \(s(\delta'_A-\delta'_B)\) to that ratio slope. Fitting the first shape requires \(s=5/(21\sqrt3)\) and fitting the second requires \(s=5/(13\sqrt3)\). Thus one additional scalar cubic face coefficient also fails. These comparisons use classical geometry for the reference and exact ground energy for the quantum candidate. They are mathematical tests of the proposed identification.

The exact calculation extends to every radius ratio. In units with \(a=1\) write \(D=1+b+b^2\). Summing the full angle and area variations on the nine simplices in the rational truncated series ring \(\mathbb Q(b)[u]/(u^4)\) gives
\[
 H_A'''=\frac{243(-3b^3+5b^2+5b+5)}{D^4},\qquad
 H_B'''=\frac{243b^2(5b^3+5b^2+5b-3)}{D^4}.
\]
Their differences from the respective oscillator predictions are strictly negative for every \(b>0\) in this normalization, as can be checked by putting them over common positive denominators. Restoring the units of \(u\) and using \(D=a^2+ab+b^2\), the two ratio slopes simplify to
\[
 s_{\rm Regge}=\frac{8(b-a)}{D},\qquad
 s_{\rm osc}=\frac{3(b-a)}{ab}.
\]
For unequal radii \(0<s_{\rm Regge}/s_{\rm osc}=8ab/(3D)<8/9\). Even a shape-dependent *common* gain cannot restore this relative response. The fifth-order comparison thus provides an exact failure across the full family for the specified vacuum and decoder. Both faces still refer to supplied coarse transports. A shared microscopic curvature dynamics would have to account for the interior response that these independent measurements miss. [Rational-function certificate](scripts/tensor_regge_cubic_insertion.py)

## How much of the failure is specific to these oscillators?

Suppose the two plane Hessians are \(A(a,b,u)F(\delta_A,\delta_B)\) and \(A(a,b,u)F(\delta_B,\delta_A)\). Allow any smooth nonvanishing common calibration \(A\) and a single geometry-independent response function \(F\) with a third-order Taylor expansion at zero. Vanishing constant and linear responses for all shapes remove its terms of degrees zero and one. Write \(P_2,P_3\) for its two next homogeneous Taylor terms. Matching the leading plane ratio on all shapes would require
\[
 P_2(x,y)y^2=P_2(y,x)x^2,\qquad
 x=\delta'_A=3\sqrt3/b,\quad y=\delta'_B=3\sqrt3/a .
\]
As \(a,b\) vary this is a polynomial identity on a positive open set. Comparing coefficients forces \(P_2(x,y)=c x^2\), \(c\ne0\). The first derivative of the logarithmic ratio would then be
\[
 \frac3a-\frac3b+\frac{P_3(x,y)}{cx^2}-\frac{P_3(y,x)}{cy^2}.
\]
At \(a=1\) this expression is a finite Laurent polynomial in \(b\), since \(x=3\sqrt3/b,\ y=3\sqrt3\). The Regge result \(8(b-1)/(1+b+b^2)\) is not such a polynomial. Multiplying by a sufficiently high power of \(b\) and the denominator, then evaluating at a nonreal cube root of unity, gives a contradiction. Thus even mixed cubic functions of the two supplied deficit angles fail throughout an open interval of ratios in this class. Relative information about shape in the two channels, additional variables, or different regularity assumptions fall outside this argument.

This is a finite-cell diagnostic. For example, assume a shape-regular smooth classical mesh with \(a,b\) proportional to \(\ell^2\), bounded curvature \({\cal R}\), \(u=O({\cal R}\ell^4)\) as follows from the deficit slopes, and infinitesimal displacements bounded in length by \(O(\ell)\). In geometric action units the mismatched \(u^3|x|^2\) term then has magnitude \(O({\cal R}^3\ell^8)\) per cell, or \(O({\cal R}^3\ell^4)\) upon summing over \(O(\ell^{-4})\) cells in fixed four-volume. This counts just the specified Taylor coefficient under those smooth scalings. Quantum fluctuations, other vertices, mesh gluing and the constraint algebra are uncontrolled by that counting. A mismatch in a finite-cell response alone does not settle whether a Lorentzian continuum limit agrees with GR.

## What an interior coordinate change can hide

For fixed squared radial edge readouts the fifth-order discrepancy is measurable. Allow a new, shape-dependent definition of all four insertion coordinates and even the entire centered position phase can be matched locally. To see this, subtract each action's critical value and divide by \(u^2\), using its analytic extension to \(u=0\). Call the resulting functions \(G_\star(u,x)\) and \(G_{\rm vac}(u,x)\). Both vanish with zero gradient at \(x=0\) and both have negative-definite position Hessians in a sufficiently small chart at fixed positive radii. Taylor's integral formula gives
\[
 G_\star(u,x)=-\tfrac12 x^T K_\star(u,x)x,\qquad
 K_\star(u,x)=-2\int_0^1(1-t)\,\nabla_x^2G_\star(u,tx)\,dt>0 .
\]
The oscillator is exactly quadratic in \(x\), with positive matrix \(K_{\rm vac}(u)\) by the same convention. The map \(x\mapsto K_{\rm vac}(u)^{-1/2}K_\star(u,x)^{1/2}x\) therefore identifies their centered phase functions. It is a local diffeomorphism by its invertible derivative at zero and is equivariant under the symmetries of the triangles. At the calibrated flat point its derivative is the identity. Its next derivative supplies the independent plane gains excluded in the fixed detector. Using the same abstract symbol for both positions would conceal this change of measurement. Integrating over a changed coordinate also transforms its measure.

The value of the stationary action as a function of measured **boundary** lengths is unchanged by interior reparameterization. Two derivatives with respect to particular disjoint boundary edge pairs give opposite signs in the refined star and the full earlier oscillator vacuum. These survive the addition of any sum of individual boundary-tetrahedron terms. This provides a separate test without identifying an interior coordinate. [Boundary measurement and assumptions](REGGE_BOUNDARY_MOMENTUM_RESPONSE.md)
