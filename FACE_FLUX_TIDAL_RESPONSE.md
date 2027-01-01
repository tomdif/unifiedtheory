# Spin gradients, face flux, and the graviton tidal response

There are three different measurements here. A positive spatial gradient acting on a genuine Levi-Civita spin-two probe falls short of the required tidal coupling. Tracking the **coordinate flux through a face** in time supplies the missing quarter. A single autonomous coarea field with an independently flat spin connection also gives the correct on-shell three-wave vertex. Its longitudinal dynamics already differs from Einstein gravity. The common normalization in these calculations is unit flat wave speed and the measured spatial metric. [Helicity test and the target tidal coefficient](SPIN_TWO_SELF_SOURCE_HELICITY.md)

## Sharp bound for positive spatial hopping

Let \(h_{jk}\) be a symmetric trace-free tensor in a local orthonormal frame and use the spatial Levi-Civita connection. Write \(T_{ijk}=\nabla_i h_{jk}\), \(I_0=|T|^2\), \(X=T_{ijk}T_{jik}\), and \(V_k=T_{iik}\). A rotation-invariant real positive first-gradient square is \(\tfrac12\sum_{l=1}^3 w_l|P_l T|^2\) with \(w_l\ge0\), because coupling spatial spin one with spin two gives inequivalent irreducibles of spins one, two and three, each once. Their squared norms are
\[
 |P_1T|^2=3|V|^2/5,\quad
 |P_2T|^2=2I_0/3-2X/3-|V|^2/3,\quad
 |P_3T|^2=I_0/3+2X/3-4|V|^2/15.
\]
The spin-three part is the completely symmetric trace-free projection. The spin-one component is \(3(\delta_{ij}V_k+\delta_{ik}V_j-2\delta_{jk}V_i/3)/10\). These formulas give the spin-two complement by subtraction. At flat metric the integrated \(X\) is \(\int |V|^2\). Thus a unit TT spatial stiffness fixes \((w_3+2 w_2)/3=1\), leaving a coefficient \(\gamma=w_3-1\in[-1,2]\) multiplying \(X\) inside the square.

Under an integral with no boundary contribution, integration by parts and the tensor commutator give
\[
 \int (X-|V|^2)=\int \left(R_{aibj}h_{ab}h_{ij}-\mathrm{Ric}_{ij}h_{ia}h_{ja}\right).
\]
The three-dimensional Riemann decomposition for trace-free \(h\) gives \(R_{aibj}h_{ab}h_{ij}=-2\mathrm{Ric}_{ij}h_{ia}h_{ja}+R|h|^2/2\). A linear TT background \(H\) has zero *spatial scalar curvature* but generally nonzero *spatial Ricci tensor*. The first variation of \(|V|^2\) is zero between two flat TT probes. Hence, relative to the rough gradient square, the marked probe action gains
\[
 \alpha_{\rm spatial} R^{(1)}_{aibj}(H)h_{ab}h_{ij},
 \qquad \alpha_{\rm spatial}=3\gamma/4\in[-3/4,3/2].
\]
The one-field Hessian criterion requires \(\alpha=-1\). A purely spatial positive first-gradient square would need \(w_3=-1/3\), negative on a symmetric trace-free rank-three jet. A finite collection of unfrustrated link differences of bounded range gives such a positive jet form in its usual continuum scaling: a link path's curvature correction is order \(a^2\) before division by the spacing \(a\). Anisotropic constant coefficients that matched **all** rotated probes could be rotation-averaged to a positive isotropic solution, also impossible. Spin-zero trace gradients can mix with the spin-one divergence, but both vanish on the unperturbed TT probes. These conclusions leave room for temporal couplings and other microscopic degrees of freedom. [Bourguignon Laplacian and Weitzenböck decomposition](https://arxiv.org/abs/1908.02024) · [Casimir and direct gradient checks](scripts/tensor_spin_gradient_tidal_bound.py)

## The electric term of a measured face flux

Let \(B_{ij,a}\) be an independent vector-valued spatial two-form with internal orthonormal spin label \(a\). Identify its spatial Hodge dual, in an orthonormal frame, with \(h_{ba}\) on the symmetric TT probe. Use a spatial Hodge energy
\[
 \tfrac12\big(\|d^\Omega B\|^2+\|\delta^\Omega B\|^2\big)
\]
with the torsion-free spin connection on the internal index. Under the spatial Hodge star this is the vector-valued one-form gradient square \(\tfrac12\int (I_0-X+|V|^2)\), giving \(\alpha_{\rm spatial}=-3/4\).

In synchronous time use the ordinary electric term of the *coordinate* two-form with its metric norm. For background \(q=I+g H\), choose the symmetric coframe \(e=I+gH/2+O(g^2)\). The coordinate dual-density matrix \(b^i{}_a=\epsilon^{ijk}B_{jk,a}/2\) is \((\det e)e^{-T}h\) in this frame convention. On the trace-free background its orthonormal electric field is \(\dot h-g\dot H h/2+O(g^2)\). The internal time rotation vanishes to linear order in this choice of frame. In the stationary functional with sign \(H-P\dot Q\), the resulting additional term after integrating by parts is
\[
 -\frac g4\mathrm{tr}(\ddot H h^2).
\]
The free background satisfies \(\ddot H=\Delta H=-2\mathrm{Ric}^{(3,1)}(H)\). Thus the temporal contribution is \(-g R^{(1)}_{aibj} h_{ab}h_{ij}/4\). Together the magnetic and electric contributions give **\(\alpha=-1\)**, including its sign and relative normalization, using first differences and the ordinary flux metric. A vector-valued spatial one-form held fixed in coordinate components has the opposite electric term and total \(\alpha=-1/2\). Identical flat TT dispersion therefore does not decide the result. Direct evaluation of both temporal actions confirms the signs for each marked leg. [Face versus line calculation](scripts/tensor_teleparallel_face_cubic.py)

If the **full** flux is specified by the very triad determining the connection, then \(B^a=*e^a\). Torsion-free compatibility gives \(d^\Omega e^a=0\), \(\nabla B=0\), hence \(d^\Omega B=\delta^\Omega B=0\) identically. The preceding nonzero Hessian concerns an independent probe. An algebraic, covariant rule assigning a vector-valued two-form to a single invertible triad without additional fields has the same problem: in the triad frame the only isotropic mixed tensor is \(cI\), and covariance under spatial basis changes fixes \(c\) over the orbit. Subtracting a reference flux introduces an independent comparison structure. Allowing an unrestricted connection to minimize only those two squares likewise allows their zero-energy Levi-Civita configuration.

## An autonomous flat-connection alternative

Impose an independent **flat** internal spin connection. Work in its parallel gauge on a simply connected patch. The full face matrix \(b\), with positive determinant, uniquely determines the triad \(e=\sqrt{\det b}\,b^{-T}\), so \(b=(\det e)e^{-T}\). Put \(M=ee^T/\det e\). Use canonical momentum \(\Pi\) conjugate to the nine real flux entries. A positive local lattice Hamiltonian is
\[
 H=\frac{a^3}{2}\sum_x\left[
    \mathrm{tr}(\Pi^TM^{-1}\Pi)
   +\mathrm{tr}((\mathrm{curl}^{+}e)^T M\,\mathrm{curl}^{+}e)
   +\frac{|\mathrm{div}^{-}b|^2}{\det e}\right]
\]
in the bracket convention \(\{b_{ia}(x),\Pi_{jb}(y)\}=a^{-3}\delta_{xy}\delta_{ij}\delta_{ab}\). Curl acts columnwise. It uses nearest forward differences and divergence uses nearest backward differences; at flat coframe the TT wave has the continuum unit speed. The split derivatives also give the usual undoubled scalar Laplacian in the vector Hodge quadratic when curl and divergence act on the same array. The formula is the discretization of the electric norm of \(B\) and the spatial norms of \(d e\) and \(dB\). The flat connection can carry its parallel transports on the links; its flatness is an independent assumption. No reference coframe enters this Hamiltonian. One may use six symmetric positive flux coordinates in the parallel-gauge chart with the induced kinetic metric, or nine independent coordinates with additional rotational modes. Pure TT external amplitudes at this order agree in both choices. This is a classical finite lattice model on a nondegenerate chart; quantum ordering and projection of the native finite spin are further requirements.

For the cubic computation set \(e=I+\lambda h\) on symmetric TT external waves. The physical metric is \(q=I+2\lambda h+O(\lambda^2)\). Overall normalization \(1/\lambda^2\) gives the usual canonical flat action for \(h\). The face cofactor expands as
\[
 b=I-\lambda h+\lambda^2(h^2-\tfrac12\mathrm{tr}(h^2)I)+O(\lambda^3).
\]
At linear order the TT divergence term vanishes. The coefficient of \(\lambda\) in the normalized continuum \(H-P\dot Q\) is
\[
 \mathrm{tr}(h\dot h^2)+
 \mathrm{tr}[(\mathrm{curl}\,h)^T h\,\mathrm{curl}\, h].
\]
For circular polarizations \(h_i=v_i v_i^T\) with \((k_i/\omega_i)\times v_i=i\eta_i v_i\), the two terms polarize to
\[
 2\mathrm{tr}(h_1 h_2 h_3)
  \sum_{j<l}(\eta_j\eta_l-1)\omega_j\omega_l .
\]
They cancel for equal helicity. To check all mixed helicities, use a complex three-null-momentum branch with \(k_i/\omega_i=(r_i,ir_i,1)\), \(\sum_i\omega_i=\sum_i\omega_i r_i=0\). This covers generic triples up to a complex spatial rotation and reflection: the unit directions have mutual dot products one, and their differences from one direction lie on the same null line in its two-dimensional orthogonal space. The common polarization is \((1,i,0)\); the other is \((1-r_i^2,-i(1+r_i^2),-2r_i)\). With the cyclic \(A=\sum_i(v_i\cdot k_{i+1})(v_{i+1}\cdot v_{i+2})\), both sides vanish for two common polarizations. For one common polarization at leg \(i\), direct contraction gives \(A^2=-2\omega_i^2\mathrm{tr}(h_1h_2h_3)\). The displayed vertex therefore equals **\(-2A^2\)** throughout the on-shell configurations (and by continuation at degeneracies). This has exactly the scalar-calibrated Einstein three-graviton strength for \(q=I+2\lambda h\). The comparison uses two-derivative tree amplitudes in the continuum and the free TT pole.

The cubic also has a finite positive spin regulator without evaluating an operator determinant. In the six-component active block write \(b=I-\lambda Q_R\) around the flat configuration. The coframe Taylor coefficients are \(E_1=Q_R-\mathrm{tr}(Q_R)I/2\) and
\[
 E_2=Q_R^2-\tfrac12\mathrm{tr}(Q_R)Q_R+
 [\tfrac18(\mathrm{tr}Q_R)^2-\tfrac14\mathrm{tr}(Q_R^2)]I .
\]
Use symmetric operator ordering within these chart coefficients, and let \(M_1=E_1+E_1^T-\mathrm{tr}(E_1)I\). A finite Hamiltonian with the desired Taylor coefficients is half the sum of adjoint-times-operator squares of the entries of
\[
 (I-\lambda M_1/2)P_R,\qquad
 (I+\lambda M_1/2)\mathrm{curl}^+(E_1+\lambda E_2),\qquad
 (1-\lambda\,\mathrm{tr}E_1/2)\mathrm{div}^- Q_R .
\]
The positive native constraint penalty may be retained separately. For fixed box and finite occupation the collective-spin creation and annihilation matrix elements converge to the canonical ones as capacity grows. Consequently these finite polynomials have the canonical connected cubic on this domain. Canonical reordering of a cubic introduces at most linear terms, which cannot supply a connected three-leg vertex. In the two-site flat-link block, the exact \(xx\)-polarization vacuum-to-\((2,1)\) transition of the linear-in-\(\lambda\) Hamiltonian is \(-5\sqrt{1-1/R}/16\). The script checks this using the actual collective-spin lowering matrix for \(R=2,4,8,16\) and diagonalizes a positive single-polarization hopping. This two-site transition tests the finite regulator; it is not itself an on-shell scattering process. The construction changes the hopping and establishes neither finite-coupling infrared convergence nor an interacting vacuum derived from the original parent.

The choice of field for the native constraints also matters. At nonzero axial momentum, imposing \(DQ_R=0\) directly on raw flux forces \(\delta b_{zz}=0\). This physical face component is the transverse area in a diagonal coframe. Pulling the rows back to the physical metric strain instead changes their momentum metric and density calibration.

There is a direct longitudinal failure in the unrestricted one-field dynamics. For a diagonal triad \(e=\mathrm{diag}(e^{U/2+s},e^{U/2-s},e^w)\) varying only in \(t,z\), the kinetic term divided by \(\det e/2\) is \(3\dot U^2/2+2\dot U\dot w+2\dot w^2+2\dot s^2\) and the two spatial squares give \(e^{-2w}(3U_z^2/2+2s_z^2)\). The \(w\) equation at \(w=0\) for a wave in \(u=t-z\) requires \(U''=U'^2/2+2s'^2\). The Einstein null equation for the same metric gives \(U''=-U'^2/2-2s'^2\). This distinction survives an arbitrary real normalization of the shear and prevents a full Einstein interpretation of the autonomous positive model. The microscopic source of flat parallelism, longitudinal constraints, and finite-spin matter coupling remain open.

The raw cofactor calculation tested all eight helicity assignments on each factorization branch and 96 degree-one or degree-two electric marked responses. For one mixed-helicity triple the continuum target was −128. Nearest-link discretizations at spacings 0.1, 0.05, 0.025 and 0.0125 gave absolute errors 2.5811, 1.2735, 0.6341 and 0.3166. These use analytic continuation of finite-stencil symbols on continuum on-shell momenta. [Exact and finite-spacing checks](scripts/tensor_teleparallel_face_cubic.py)

The compact flat-slicing test measures the missing longitudinal kinetic coefficient directly, and a finite pulse distinguishes the two area responses at every order. [Optical focusing and four-spin clock test](COAREA_WAVE_OPTICAL_FOCUSING.md)

The constitutive comparison isolates the torsion and volume terms that first affect the pure radiative action at fourth order, and gives a scalar-flat initial geometry on which the raw spatial energy is strictly positive for every frame. [Full phase-space comparison](FACE_CONSTITUTIVE_DEFECTS.md)
