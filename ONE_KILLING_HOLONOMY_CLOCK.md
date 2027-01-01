# Spatial Lorentz holonomy and lapse response of a two-dimensional material sheet

A pinned network of positive local springs can turn two-dimensional shape energy and momentum into a spatial Poincaré holonomy. Its unique static configuration satisfies the three nonlinear Einstein initial constraints on one maximal slice of a \(2+1\)-dimensional spacetime. The same network measures the lapse that preserves maximal slicing by its response to a change of boundary rod length. This construction assumes a calibrated coupling to the shape stress and an interpretation of its rods as a spatial metric and second fundamental form. A moving microscopic vacuum implementing the full spacetime evolution remains to be derived.

## Shape ports and rod selection

Choose a bounded simply connected laboratory sheet with conformal coordinates \(x,y\), zero Dirichlet rod offsets and smooth inputs. For a hyperbolic shape \((p,q)\) use the tangent vectors \(Y_i=(\partial_i p,e^p\partial_iq)\), orthonormal momentum components \(m=(\pi_p,e^{-p}\pi_q)\), and \(j_i=m\cdot Y_i\). The components \(\pi\) are matter momenta per coordinate area. Write \(I>0\) for the shape action normalization and \(\kappa>0\) for the stress coupling. Here the two-dimensional material carrier is assumed to have this leading target metric. In a four-dimensional spacetime with one spacelike Killing field these two fields have the interpretation of its norm and dualized twist. A two-Killing shear experiment alone does not establish this interpretation of its ports.

First select two response fields \(W_i\) by \(\Delta W_i=\kappa j_i\). Form
\[
 L_{ij}=\partial_iW_j+\partial_jW_i-\delta_{ij}\partial_kW_k,
 \quad f=\frac{\kappa I}{2}\sum_i|Y_i|^2,\qquad
 g=\frac{|L|^2+\kappa |m|^2/I}{2}.
\]
The scalar rod offset is selected by
\[
 -\Delta\sigma=f+g e^{-2\sigma}.
\]
Its local energy at fixed inputs is \(\int[|\nabla\sigma|^2/2-f\sigma+g e^{-2\sigma}/2]\), strictly convex at the stated boundary condition. Existence follows by the direct method or by a subsolution \(0\) and supersolution satisfying \(-\Delta v=f+g\), \(v|_\partial=0\). The maximum principle gives \(0\le\sigma\le v\). Both smooth finite data and the finite Dirichlet graph with its nearest-neighbor Laplacian have a unique solution.

There is also a joint nonnegative local implementation with potential equal to the sum of squares of all the displayed Laplacian residuals. At fixed finite mesh its unique zero is the same configuration. Its sublevels are bounded. Bounded first residuals bound \(W\) by invertibility of the pinned Laplacian. Then \(g(W)\) is bounded, and the map \(s\mapsto(-\Delta)s-g e^{-2s}\) is strongly monotone with constant the lowest eigenvalue of the Dirichlet Laplacian; bounded second residuals bound \(s\). Adding ordinary positive rod kinetic energy \(\sum P^2/(2M)\) gives a confining finite-dimensional Schrödinger operator with a unique ground. A wave packet of width \(M^{-1/4}\) at the zero has energy \(O(M^{-1/2})\). Every closed set separated from the zero has potential bounded below by a positive constant, so the ground-state probability outside any neighborhood vanishes as \(M\to\infty\). This proves a conditional physical ground-state readout when the measured stress is held fixed. The estimate is for each fixed regulator and does not include shape measurement backreaction or a simultaneous continuum limit.

## The noncommuting spatial connection

Read \(q_{ij}=e^{2\sigma}\delta_{ij}\) and \(K_{ij}=L_{ij}\), with the convention \(K=(\dot q-\mathcal L_\beta q)/(2N)\). The independent extrinsic-curvature components are \(L_{xx},L_{xy},L_{yy}=-L_{xx}\). The wave-map normal energy density and normal–tangential stress are
\[
 T_{nn}=\tfrac12[I e^{-2\sigma}\sum_i|Y_i|^2+
                       e^{-4\sigma}|m|^2/I],\qquad
 T_{ni}=e^{-2\sigma}j_i .
\]
Since \(R^{(2)}=-2e^{-2\sigma}\Delta\sigma\) and \(D^jK_{ji}=e^{-2\sigma}\partial^j L_{ji}\), the selected fields obey
\[
 R^{(2)}-K_{ij}K^{ij}=2\kappa T_{nn},\qquad
 D^jK_{ji}=\kappa T_{ni}.
\]
The stress gain is an input. A direct group measurement checks the quadratic term in the first equation.

In a frame with metric \(\mathrm{diag}(-1,1,1)\), use boosts \(B_1,B_2\) with entries \((B_i)^0{}_i=(B_i)^i{}_0=1\), and rotation \(J=[B_1,B_2]\), \(J^1{}_2=1\). The connection and translational coframe on the sheet are
\[
 \omega=(\sigma_y dx-\sigma_x dy)J+
                e^{-\sigma}L_{ia}\,dx^i B_a,
 \qquad e=(0,e^\sigma dx,e^\sigma dy).
\]
The rotational component of \(F_{xy}\) is \(-\Delta\sigma+e^{-2\sigma}\det L\). The boost commutator supplies \(\det L=-|L|^2/2\); changing that gain in the springs would leave curvature dependent on \(L\) in addition to the measured stress. Direct differentiation in the boost components gives \(e^{-\sigma}(\partial^i L_{iy},-\partial^i L_{ix})\). The result is
\[
 F_{xy}=\big[f+\tfrac{\kappa}{2I}e^{-2\sigma}|m|^2\big]J
             +\kappa e^{-\sigma}(j_y B_1-j_x B_2),
 \qquad (de+\omega\wedge e)_{xy}=0 .
\]
The vanishing normal translational component uses symmetry of \(L\). The spatial translational components cancel against the intrinsic rotation. The rotation coefficient dominates the magnitude of the boost coefficients by Cauchy–Schwarz for the positive carrier. This is a statement about the spatial face in three-dimensional spacetime. Time–space faces still contain independent information.

Finite faces require internal comparison of frames. If \(U_1,U_2\) are positive-orientation loops on adjacent squares, based at their respective lower left corners, and \(T\) is the bottom edge transport from the first base point to the second in the matrix-product convention used here, their rectangular exterior is exactly \((T U_2 T^{-1})U_1\). The common edge cancels. The reversed product generally differs. Simple addition of two externally reported stress vectors loses this information. Group-valued momentum in \(2+1\) gravity has been studied for point particles. The calculation here concerns the flux of a smooth shape carrier and includes translation holonomy. [Matschull and Welling, *Quantum Mechanics of a Point Particle in 2+1 Dimensional Gravity*](https://arxiv.org/abs/gr-qc/9708054)

## The boundary clock and canonical response

Change the boundary value of \(\sigma\) by a constant \(s\), retaining fixed coordinate shape data and \(W\). The response \(N=\partial_s\sigma|_{s=0}\) satisfies
\[
 (-\Delta+2g e^{-2\sigma})N=0,\qquad N|_\partial=1 .
\]
The maximum principle bounds it by \(0<N\le1\). In physical variables, \(\Delta_qN=N(K_{ij}K^{ij}+\kappa e^{-4\sigma}|m|^2/I)\). This is precisely the maximal-slicing lapse equation, since the trace-reversed wave-map stress gives \(R_{nn}=\kappa e^{-4\sigma}|m|^2/I\). Its coefficient is fixed by the derivative of the original rod force. Independently appended clocks with the same homogeneous value can fail this measurement.

One positive material observable is the total outward force
\[
 H_\partial=-\kappa^{-1}\oint\partial_n\sigma
       =\kappa^{-1}\int(f+g e^{-2\sigma}) .
\]
Giving it the role of a canonical matter Hamiltonian is a further dynamical choice. It has a computable response. For variations at fixed boundary values Green's identity with the preceding \(N\) gives
\[
 \delta H_\partial=\kappa^{-1}\int N(\delta f+e^{-2\sigma}\delta g).
\]
The terms independent of \(\delta L\) give exactly the zero-shift matter Hamiltonian variation with weight \(N\), holding the selected metric fixed in that variation. The remaining contribution is \(\kappa^{-1}\int Ne^{-2\sigma}L:\delta L\). Integrating by parts twice against the equations for \(W\) gives \(\int \beta^i\delta j_i\), where
\[
 \Delta\beta_i=-2\partial_j(Ne^{-2\sigma}L_{ij}),\qquad
       \beta|_\partial=0 .
\]
Consequently the canonical shape velocity has both the lapse and the advection found from these rods. Arbitrary Dirichlet solutions for \(W\) only force the divergence of \(\mathcal L\beta+2Ne^{-2\sigma}L\) to vanish, where \(\mathcal L\beta\) denotes the flat tracefree symmetrized gradient. An extra boundary-dependent transverse-traceless tensor can remain in the metric velocity.

There is a precise conditional selection for that boundary obstruction. Permit every divergence-free tracefree addition \(\tau\) to the prescribed \(L\). Require the measured \(H_\partial\) to be stationary under those additions. The resulting condition is
\[
 \int N e^{-2\sigma}L:\delta\tau=0
       \quad\text{for every divergence-free tracefree }\delta\tau .
\]
The orthogonal complement of these tensors is the image of \(\mathcal L\) on Dirichlet vector fields. Indeed \(\mathcal L^*=-2\,\mathrm{div}\), and on \(H^1_0\) integration by parts gives \(\|\mathcal L v\|_2^2=2\|\nabla v\|_2^2\), so its image is closed. This eliminates the remaining tensor and produces the full tracefree conformal coordinate condition. On a compatible finite graph the orthogonal-complement statement is ordinary matrix algebra. For a mass-lumped positive finite Dirichlet Laplacian, positive weights on all stress cells, and total flux equal to the weighted source sum, a finite-mode minimum exists. A bound on \(H_\partial\) bounds \(\sigma\) through the positive Dirichlet Green matrix, then bounds every component of \(L\) through the weighted sum of \(e^{-2\sigma}|L|^2\). No continuum cutoff-uniform quantum selection of these boundary modes is assumed. The extra stationary selection is different from merely pinning \(W\).

## An independent finite-face test

The test excites both target polarizations and both components of the canonical momentum with smooth nonseparable functions on a square. The spatial target Jacobian at the reported detector is \(0.3117188\). The program solves the local static rods, constructs the four affine Lorentz matrices from the resulting triad and extrinsic curvature, and multiplies full \(ISO(2,1)\) link exponentials around each face. At spacings \(1/16\) and \(1/128\), errors in the Lorentz curvature divided by face area are \(0.01526\) and \(0.000323\); translation errors are \(0.00951\) and \(0.000205\). The pointwise Lorentz commutator norm approaches \(0.03493\). For two adjacent fixed quarter-width squares, exact ordered composition holds to floating-point precision, whereas the reversed ordering still differs by \(0.001877\) at the finest spacing. At 32 cells per side direct boundary perturbations give a minimum lapse of \(0.98692333\), and independently varying the input momentum amplitude gives flux-energy derivative \(0.29828640\), agreeing with the response formula. The finite-difference simulation uses the pinned \(W\) prescription. [Executable holonomy and boundary-response check](scripts/tensor_one_killing_holonomy_clock.py)

A full one-Killing vacuum construction still requires physical readouts for the norm and twist, restoration of the fiber connection from its dual field, clock evolution consistent with all time–space faces, and appropriate boundary conditions. Finite massive rods with fixed prepared inputs establish a positive conditional solver. Coupling their quantum ground to evolving matter, while keeping the same Hamiltonian and constraints, is an additional problem.

## A local realization of the flux as the slow energy

In a second finite implementation store the two independent components of the tracefree tensor \(K\) directly. Use a compatible discrete divergence \(C\) and local matter sources. The following Hamiltonian is nonnegative and has finite spatial range:
\[
 H_{\Gamma,\mu}=\frac{|P_{\rm rod}|^2}{2\mu}
  +\frac{\Gamma}{2}\left(
      \|CK-\kappa j\|^2+
      \|(-\Delta)\sigma-f-g(K)e^{-2\sigma}\|^2\right)
  +\frac1\kappa\sum_{\rm cells} w_i[f+g(K)e^{-2\sigma}]_i .
\]
The cell weights are positive; take zero Dirichlet offsets on the scalar rods. The last term is a specified local positive choice of energy. It includes the dust-free shape energy and the extrinsic rod strain cost, and equals the measured flux on the constraints. The stress coupling and this energy assignment are microscopic choices. Altering them changes the response.

For fixed source data and a surjective divergence on the retained source rows, the limit of the classical minimum as \(\Gamma\to\infty\) is the constrained **minimum** of the flux over all divergence-free additions to \(K\). Indeed a feasible configuration gives a uniform upper bound; positivity bounds every \(f_i+g_i e^{-2\sigma_i}\) separately. The second residual then bounds \(\sigma\) via the fixed Dirichlet Green matrix. The strain term bounds \(K\), and both residuals vanish along minimizing subsequences. Conversely every feasible configuration is an upper-bound trial. If the rods are quantized while the sources remain fixed, their ground energies have the same limit when \(\mu/\Gamma\to\infty\) in fixed mesh units. A smooth localized trial of width \((\mu\Gamma)^{-1/4}\) at a feasible minimizer costs \(O(\sqrt{\Gamma/\mu})\). The potential lower bound gives the reverse inequality.

Classical moving shape sources admit a different limit. Use canonical shape variables \(z=(p,q,\pi_p,\pi_q)\) and let \(R\) denote the rods. Near a constant, zero-momentum shape, the constraint Jacobian has full row rank: the momentum block is the surjective discrete divergence and the scalar block is the Dirichlet Laplacian. The Hessian of the constrained flux is positive on its tangent fiber, since at the trivial solution that fiber consists of freely varying transverse-traceless strains with a positive quadratic energy. The constrained stationarity and multiplier equations therefore have a smooth strict minimizing branch near trivial data. The equation for finite penalty changes constraint zero to constraint equal to multiplier divided by \(\Gamma\). The implicit function theorem gives convergence of the finite-penalty branch and its first derivatives. These are fixed-mesh, local-in-data assertions. In a neighborhood of the trivial data the uniform compact sublevels and unique zero at trivial data exclude a disconnected competing global minimum approaching zero energy.

For fixed sufficiently large \(\Gamma\), write the classical local potential as \(U(z,R)\), its minimum branch as \(r(z)\), and \(U_*(z)=U(z,r(z))\). Set \(v=r_z J_{\rm can}\partial_z U_*\). On a compact time interval in this branch use the modulated energy
\[
 \mathcal E=\frac{|P_{\rm rod}-\mu v|^2}{2\mu}
             +U(z,R)-U(z,r(z)).
\]
The exact Hamilton equations give \(\dot z=J_{\rm can}U_z\) and \(\dot P_{\rm rod}=-U_R\). The potentially linear terms from \(U_R\cdot v+(U_z-\partial_zU_*)\cdot\dot z\) cancel because \(U_{Rz}+U_{RR}r_z=0\). The remaining terms are bounded by \(C(\mathcal E+\sqrt{\mu\mathcal E})\) using the strictly positive rod Hessian. With prepared initial data \(\mathcal E(0)=O(\mu)\), Grönwall's inequality gives \(R-r(z)=O(\sqrt\mu)\) and the same finite-time error for the canonical slow trajectory. Taking \(\mu\to0\) first and \(\Gamma\to\infty\) second yields classical Hamiltonian motion generated by the selected flux. This is a classical, finite-sheet result. The heavy-mass localization of the quantum calculation has a different order of limits.

A separate finite check in the script uses the exact negative-adjoint divergence and the full null space of that divergence. Optimizing the physical energy decreases the pinned particular solution's flux from \(0.9121634022\) to \(0.9121621058\); the part of the required shift outside the range of the strain map decreases from \(0.0121885\) to \(1.21\times10^{-8}\). The small change in energy is sufficient to change a boundary-sensitive tensor equation. This finite example uses shape and stress cells with Dirichlet shifts at the edge; it tests the operator selection separately from the refining holonomy test.

## Why a fully fixed boundary fails the temporal metric test

There is a direct obstruction even with freely selected divergence-free strains. Work on a disk of coordinate radius \(R_0\) and retain \(\sigma=0\) and \(\beta=0\) on its boundary for all times. With lapse positive there, the material boundary metric has zero time derivative. The tangential part of the Lie derivative of the metric vanishes because the shift vanishes on the whole boundary. The geometric definition of the extrinsic curvature therefore requires \(K_{tt}=0\) for its unit **spatial tangent** \(t\). Maximal slicing gives \(K_{nn}=0\) for its outward spatial normal \(n\).

But the spatial momentum constraint implies, for the laboratory dilation vector \(x\),
\[
 \kappa\int_D x\cdot j\,d^2x
    =R_0\int_{\partial D}K_{nn}\,d\ell .
\]
Integration by parts leaves no interior term because \(K\) is tracefree. For a smooth radial bump \(p=\phi(r)\), choose \(\pi_p=r\phi'(r)\) and \(\pi_q=0\). Then \(x\cdot j=r^2|\phi'(r)|^2\) has a strictly positive integral even if the bump is supported away from the boundary. One may put an independent nonradial bump in \(q\) to make the shape map rank two on an open set. The contradiction is independent of the free transverse-traceless strains. In the radial case the explicit solution is \(K_{nn}(r)=\kappa r^{-2}\int_0^r s^2j_r(s)ds\).

Thus a true spacetime development for arbitrary such data needs a responding boundary metric, a moving boundary or different flow data. For a fixed coordinate wall with zero shift, the missing local response is \(\dot\sigma|_\partial=N e^{-2\sigma}K_{tt}^{(\delta)}\), where \(t\) is unit length in the coordinate metric. It can be measured as boundary strain. Imposing it as a feedback rule still leaves its autonomous material origin to establish.

## A boundary-free clock with moving global rods on the torus

A second realization removes the wall entirely. Give the sheet the topology of a marked flat reference torus of coordinate area \(V_0\). Let its two global shape rods record a constant positive matrix \(B\), \(\det B=1\), with independent canonical momenta. Use \(q=e^{2\sigma}B\) and prescribe a spatially constant, nonzero mean curvature \(k\), with clock parameter \(\tau=-k\). The clock choice, the normalization of these global momenta, and the identification of local rod area as a positive energy are material inputs. The calculations below test these assignments against full classical CMC reduction.

At each fixed clock value solve
\[
 \Delta_B W_i=\kappa j_i,\quad
 L_{ij}=(\mathcal L_BW)_{ij}+t_{ij},\quad
 -\Delta_B\sigma+\frac{k^2}{4}e^{2\sigma}
        =f+g e^{-2\sigma}.
\]
Here \(W\) has zero mean, \(t\) is a constant tracefree tensor, \(f=\kappa I B^{ij}Y_i\cdot Y_j/2\), \(g=(|L|_B^2+\kappa|m|^2/I)/2\), and \(K=L+(k/2)q\). Momentum solvability requires both translation charges \(\int j_i=0\). Constant divergence-free tracefree tensors on the torus are its two independent global strains; at every nonzero Fourier momentum the divergence is invertible on tracefree symmetric two-tensors. The global strains remain physical when the sheet has no wall.

The scalar energy functional contains \(k^2e^{2\sigma}/8\) in addition to the gradient, source and exponential terms of the disk problem. It is strictly convex. A sufficiently large constant is a supersolution. For a subsolution let \(-\Delta_B v=f+g-\overline{f+g}\), take \(v-C\) and increase \(C\) until \(e^{-2(v-C)}\ge1\) and \(k^2 e^{2(v-C)}/4\le\overline{f+g}\). This works for smooth nonnegative sources with positive mean \(\overline{f+g}\) and gives a unique smooth solution. If both sources vanish identically, integrating the constraint precludes a positive finite area at nonzero \(k\).

The single nonnegative volume observable
\[
 H_Y=\frac1{2\kappa}\int e^{2\sigma}
\]
produces a nonuniform positive lapse. Define
\[
 D=-\Delta_B+\frac{k^2}{2} e^{2\sigma}+2g e^{-2\sigma},
 \qquad DN=e^{2\sigma}.
\]
This response can be measured by adding a small source proportional to the current volume to the scalar rod and reading its linear displacement. The maximum principle gives \(N>0\) on the smooth torus. In geometric units this is the CMC lapse equation \(( -\Delta_q+|K|_q^2+R_{nn})N=1\), which generates \(\dot k=-1\). A boundaryless maximal slice with \(k=0\) and nontrivial positive sources cannot supply this construction; the integrated Hamiltonian constraint rules it out.

At fixed \(B,k\), differentiating \(H_Y\) yields \(\kappa^{-1}\int N(\delta f+e^{-2\sigma}\delta g)\) for shape, momenta or mean-strain changes. To calibrate the global momenta, choose any two coordinates \(\xi\) on the matrix \(B\) and use
\[
 \Pi_\xi=\frac{V_0}{2\kappa}t^{ij}\partial_\xi B_{ij},
 \qquad t^{ij}=B^{ia}B^{jb}t_{ab}.
\]
Three independent comparisons verify the classical reduced generator.

1. The matter part gives the measured lapse kinetic and spatial wave-map response and a periodic shift from the variation of \(W\), as on the disk. Coordinate translations are residual symmetries, so one may set the mean shift to zero.
2. Hamilton's equation for the two global rods gives \(\dot B=(2/V_0)\int Ne^{-2\sigma}L\). This supplies exactly the constant tensor in \(\mathcal L_B\beta=\dot B-2Ne^{-2\sigma}L\), and the ordinary periodic shift equation gives its divergence. No zero-mean divergence-free tracefree tensor remains. The full tracefree isothermal coordinate condition therefore holds on the torus. Dropping the global momenta would lose this equation.
3. Independently, pull the Einstein canonical one-form back to the specified slice and coordinate gauges. With \(P^{ij}=\sqrt{q}(K^{ij}-kq^{ij})/(2\kappa)\), direct contraction gives
\[
 \int P^{ij}\,d q_{ij}=\Pi_\xi d\xi-\frac{k}{2\kappa}dV,
 \qquad V=\int e^{2\sigma}.
\]
The divergence-generated piece \(\mathcal L_B W\) has zero mean and drops out of the global contraction. Discarding the total differential \(-d(kV)/(2\kappa)\) leaves \(-H_Yd\tau\), together with the ordinary matter and global-modulus canonical one-forms. The continuum volume generator thus agrees with the full gauge-fixed Einstein–wave-map reduction wherever the smooth CMC and isothermal charts, translation constraints and canonical matter description apply. Here the Einstein canonical action is an independent comparison for the proposed positive Hamiltonian. It does not select the stress coupling or build an autonomous microscopic York clock. [Moncrief, *The Reduction Problem for Einstein's Equations*](https://maths.anu.edu.au/files/CMAProcVol19-Moncrief.pdf)

A finite positive material realization uses the residual-square mechanism above with \(L=\mathcal L_BW+t(B,\Pi)\), the displayed CMC scalar row, and local positive energy \(\sum_i w_i e^{2\sigma_i}/(2\kappa)\) in place of the disk flux density. The global rods and matter remain slow canonical variables. At fixed finite compatible mesh, the rows have a unique smooth minimizing zero after the translation modes of \(W\) are removed. In a nondegenerate small neighborhood with nonzero mean source the prepared classical reduction follows by the same penalty and small-inertia argument on a compact interval bounded away from \(k=0\). An explicit dependence on the smooth clock parameter adds bounded terms to the modulated-energy estimate; include \(\partial_\tau r\) in the reference rod velocity. For fixed-source quantum energy convergence it suffices, for example, that \(|m|\) be bounded below on every cell, the scalar discretization have a Dirichlet-form Laplacian satisfying the maximum principle, and the row and volume weights be positive. Then bounded volume bounds every \(\sigma_i\) above and the scalar equation at a minimum bounds it below on low-residual sublevels. The volume target is therefore reached with the heavy-mass ground limit. This fixed-source limit establishes neither a common quantum/fast classical limit nor uniform estimates as the spatial regulator is removed. The global marking and its two synchronized rods are present in the model. A global four-dimensional circle lift additionally requires the closed dual twist curvature to have appropriate periods. A trivial bundle permits zero flux; the numerical data use zero mean conjugate twist momentum.

### Tests that distinguish moving global rods

On spatially uniform data with a single diagonal modulus \(B=\mathrm{diag}(e^{2s},e^{-2s})\), put \(t=\mathrm{diag}(e^{2s}h,-e^{-2s}h)\). Then \(\Pi_s=2V_0h/\kappa\) and
\[
 e^{2\sigma}=\frac{\sqrt{4h^2+2\kappa|m|^2/I}}{|k|},
 \quad N=k^{-2},\quad
 \dot s=\frac{h}{|k|\sqrt{4h^2+2\kappa|m|^2/I}} .
\]
For \(m=0\), \(h\ne0\) the two proper torus lengths scale with Kasner exponents \(1,0\), in either order. A fixed conformal torus shape would miss even this locally flat vacuum history.

There is also an exact nonlinear shape torque from matter with *zero* initial global and matter momenta. In this case \(g=0\). Integrating the constraint gives \(H_Y=(I/k^2)\int B^{ij}Y_i\cdot Y_j\). In a rectangular torus at \(s=0\), choose target coordinates \(p=\epsilon\cos(k_x x)\), \(q=\eta\cos(k_y y)\) with nonzero allowed frequencies. The two target gradients are independent away from the nodal lines. Direct canonical differentiation gives
\[
 \dot\Pi_s=\frac{IV_0}{k^2}
 \left[\epsilon^2 k_x^2-\eta^2 k_y^2\,I_0(2\epsilon)\right],
\]
where \(I_0\) is the modified Bessel function. The second term samples the nonlinear hyperbolic target metric. Thus even rods initially at rest require independent canonical evolution when the mean stress is anisotropic.

The executable varies the true CMC area after solving the nonlinear scalar row at altered values of each global momentum. A skew torus with inhomogeneous shape, nonzero momentum and unit coordinate area gives \(H_Y=2.569327889\), both measured modulus rates \((0.14120950,-0.11723450)\), and a full periodic shift residual of \(1.7\times10^{-16}\). A second test changes the diagonal reference modulus at zero matter and global momenta. The measured torques on 9, 17 and 33 cells per direction are \(3.09995630\), \(3.49324524\) and \(3.61277509\). Each agrees with the local finite-difference torque to the test tolerance and approaches the continuum value \(3.65675022\). These examples use odd periodic meshes and local skew-adjoint centered derivatives, with both global zero modes treated explicitly. This finite comparison gives no ultraviolet control of that discretization. [Independent torus-volume and modulus checks](scripts/tensor_one_killing_york_torus.py)

The finite-time test moves both global rods. For uniform data, set \(D=\sqrt{2(|t|_B^2+\kappa |m|^2/I)}\) and use logarithmic expansion time \(s_*=\log(k_{\rm initial}/k)\) for \(k>0\). The direct homogeneous rod equation gives \(B(s_*)=B(0)\exp[2s_* B(0)^{-1}t(0)/D]\); its constant generator follows from the hyperbolic geodesic Hamiltonian. Independently integrating the canonical coordinate and momentum equations from the volume energy sends global coordinate pair \((0.23,0.18)\) to \((0.59582560,-0.01101872)\) at \(s_*=0.8\). The resulting measured matrix differs from the direct solution by \(1.6\times10^{-14}\).
