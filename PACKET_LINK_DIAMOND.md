# An elementary-link Hamiltonian for a positive plaquette cost

A walker with four positions and two local colors can produce a positive Wilson-plaquette energy using nearest-link hopping alone. A stationary conjugate color at the base removes the color degeneracy. The hopping rates can make the first excitation order \(a^{-4}\) and fix the full flat-background curvature Hessian to that of \(2\kappa a[1-\operatorname{Re}\operatorname{tr}(W)/2]\) at each sufficiently small mesh. The plaquette product \(W\) is an output of the ground-energy calculation.

## Local terms and gap

Number the four vertices of an oriented plaquette \(0,1,2,3\), in cyclic order. Every directed edge \(e:s\to t\) has one elementary \(U_e\in SU(2)\). In the single-walker sector a vector has four components \(\psi_v\in\mathbb C_v^2\otimes\overline{\mathbb C_0^2}\). Only the first spin moves. Use the positive edge form \(L_e[\psi]=\|\psi_t-(U_e\otimes I)\psi_s\|^2\). With \(\beta=(|1\bar 1\rangle+|2\bar 2\rangle)/\sqrt2\) at vertex 0, define
\[
 H=\Delta(L_{01}+L_{12}+L_{23})
    +wL_{30}+\Delta |0\rangle\langle0|\otimes(I-|\beta\rangle\langle\beta|).
\]
This is a 16-state Hamiltonian. Under independent frame changes \(h_v\), each \(\psi_v\) transforms by \(h_v\otimes\bar h_0\), and \(U_{st}\) transforms by \(h_tU_{st}h_s^\dagger\). The base Bell vector is the invariant contraction in fundamental times conjugate fundamental. Each Hamiltonian term uses one edge or one vertex.

At \(w=0\) a change of basis along the three-edge tree sets its transports to identity. The unique ground state is the uniform walker times the base singlet in this basis. The singlet excitations have the path graph gap \((2-\sqrt2)\Delta\). On each of the three remaining color channels the position matrix is \(\Delta(L_{P_4}+|0\rangle\langle0|)\), with lowest eigenvalue \(\gamma\Delta\), \(\gamma=2-2\cos(\pi/9)\), by the Dirichlet/free sine modes on four sites. The additional edge is positive, so the second level stays above \(\gamma\Delta\) at all holonomies. In the tree ground its expectation is \(\mu=w[1-\operatorname{Re}\operatorname{tr}(W)/2]/2\le w\), where \(W=U_{30}U_{23}U_{12}U_{01}\). The full ground is unique and its gap is at least \(\gamma\Delta-w\) for \(w<\gamma\Delta\).

## Exact ground-energy law and flat Hessian

Let \(s=1-\operatorname{Re}\operatorname{tr}(W)/2\in[0,2]\), and let \(\lambda_1,\lambda_2,\lambda_3\) be the positive eigenvalues of the *untwisted scalar* weighted four-cycle with the same edge rates. For sufficiently small \(w/\Delta\), the exact lowest energy is the small root of
\[
 E\prod_{j=1}^3(1-E/\lambda_j)={t_{\rm eff}\over2}s,\qquad
 t_{\rm eff}=\left(3/\Delta+1/w\right)^{-1}.
\]
To prove it, diagonalize \(W\) at the base as \(\operatorname{diag}(e^{i\theta},e^{-i\theta})\). The two scalar magnetic cycles are complex conjugates. A lowest orbital of the positive-twist cycle and its conjugate can be given identical real amplitudes at the base. Equal superposition with their two matching spectator colors then gives a ground state of the hopping Hamiltonian whose base component is proportional to \(\beta\). The base pin annihilates this state, so adding it leaves the lowest eigenvalue exactly that of the scalar cycle. The gap bound above ensures uniqueness for the pinned problem.

In the scalar cycle determinant \(\det(L_\theta-E)\), only the two oriented cyclic permutations carry a twist phase. Their contribution relative to zero twist is \(2\Delta^3ws\). Also \(\prod_{j=1}^3\lambda_j=4\Delta^3w(3/\Delta+1/w)\), by any cofactor of the untwisted cycle (delete each of its four edges in turn for a spanning tree). Substitution gives the displayed equation. This is an elementary example of the connection-Laplacian determinant relation. [Kenyon, spanning forests and vector-bundle Laplacians](https://arxiv.org/abs/1001.4028)

Choose \(\kappa>0,\ \Delta=a^{-4}\), and
\[
 w={4\kappa a\over 1-12\kappa a/\Delta}.
\]
The denominator is positive at small \(a\), \(w/\Delta\to0\), and \(t_{\rm eff}=4\kappa a\) exactly. Since \(E\le\mu\) and \(\lambda_j\ge (2-\sqrt2)\Delta\), the secular equation gives the uniform all-angle estimate
\[
 0\le E-2\kappa a s\le C{(\kappa a)^2\over\Delta}s^2
\]
for all sufficiently small \(a\). In particular every Hessian at \(W=I\) matches that of the prescribed Wilson energy exactly. With \(W(t)=\exp[-it L\cdot\sigma/2+O(t^2)]\), the energy coefficient at \(t^2\) is \(\kappa a |L|^2/4\); the Hessian is \(\kappa a|L|^2/2\). Summing rings in the dimensionless spring convention gives the requested \((\kappa/2)\sum_{ij}|L_{ij}|^2\). With the untuned choice \(w=4\kappa a\), the relative Hessian discrepancy is \(O(a/\Delta)\).

For smooth bounded connections, \(W=I+O(a^2)\), hence \(s=O(a^4)\). The energy error is \(O(a^{14})\) per face for \(\Delta=a^{-4}\). The error and its first variation over \(O(a^{-3})\) faces are \(O(a^{11})\) on smooth bounded one-parameter families with \(\partial W=O(a^2)\). To check the derivative, implicit differentiation bounds the derivative of the energy error in \(s\) by \(C(\kappa a)^2s/\Delta\). These errors are relative to the full Wilson cost. Its *own* smooth total scales as \(O(a^2)\) and can change cutoff stiffness while disappearing from the smooth curvature action.

Distinct face walkers can share the very same elementary link measurements. For static classical links, or commuting multiplication coordinates on compact link group space, their conditional ground is a product. The fibre gap is bounded below independently of the number of faces. Within each single fibre the color time reversal on both spins has square \(+1\) and commutes with \(H\). The simple lowest line therefore has zero local Berry curvature. Smooth spectral projectors follow directly from the uniform gap; for instance their first derivative in the undivided link coordinates is bounded uniformly at fixed \(w/\Delta\) sufficiently small, by the resolvent formula. Dynamics of the links themselves, or adiabatic error accumulated over a growing number of plaquettes, require separate estimates.

## Four edge operators acting on the same quantum geometry

There is a version with a finite quantum register \(\mathcal K\) shared by all four directed links, without assuming commutation of their operator entries. Let each \(U_e\) be unitary on moving-color \(\otimes\mathcal K\); the spectator still stays at the base. The three-edge basis change remains exactly unitary. The kernel of the strong Hamiltonian is isometric to \(\mathcal K\) by the map \(J\) that prepares the tree-parallel uniform walker and its base singlet. The complement still has gap \(\gamma\Delta\). On this kernel the weak-edge operator \(V=wL_{30}\) is exactly
\[
 J^\dagger V J={w\over2}\left[I_{\mathcal K}
   -\operatorname{Re}\!\left({1\over2}
            \operatorname{tr}_{\rm color}(U_{30}U_{23}U_{12}U_{01})\right)\right].
\]
The partial trace follows from the Bell contraction and the operator product is ordered. Write \(P=JJ^\dagger,\ Q=I-P\). At a low energy \(E\le w<\gamma\Delta\), elimination of the excited walker states subtracts a positive term bounded in the form order by
\[
 0\le PVQ(QHQ-E)^{-1}QVP
           \le {2w\over\gamma\Delta-E}\,PVP ,
\]
since \(QHQ\ge\gamma\Delta Q\) and \(V^2=2wV\). Min-max separates the first \(\dim\mathcal K\) eigenvalues from the next one. For \(w=4\kappa a\) this realizes the desired *operator* to relative form error \(O(a/\Delta)\) in this reduction. The sharper scalar secular equation uses classical \(SU(2)\) fibres. Several different walkers simultaneously sharing noncommuting quantum registers need not give commuting strong projectors. The single-plaquette construction does not establish a uniform many-body gap for that case.

The construction adds a walker per face, a base color, a singlet interaction, specified edge rates, and existing elementary transports. Every hopping matrix uses only the elementary link it traverses. With no directed rod or other directional coupling the measured scalar is invariant under \(W\mapsto W^{-1}\), as appropriate for the positive stiffness.

The [finite checker](scripts/tensor_packet_link_diamond.py) diagonalizes the full native Hamiltonian, independently changes the four local gauge frames, tests noncommuting four-link variations, and verifies the Schur bound for a genuinely shared quantum register. Its measured quadratic coefficient was \(0.200457598\), against \(0.200457600\). The measured strong gap in units of \(\Delta\) was \(0.120614758\). For a two-state shared register the two low energies were \(0.15284054,0.25765631\); the ideal compressed Wilson operator gave \(0.15583780,0.26076495\), with the next level at \(9.72777\).

## An oriented curvature coupling from local spin exchange

Put an additional physical spin \(j>0\) at the base. The strong tree and its singlet pin leave this spin as a low register. Apply the fixed unitary \(iR\) to the arriving walker and this spin on their shared vertex as part of the weak hopping. Use
\[
 R=\Pi_{j+1/2}-\Pi_{j-1/2}={I+2\,\boldsymbol\sigma\cdot\boldsymbol J\over 2j+1}.
\]
Here \(\boldsymbol J\) is the dimensionless angular momentum of the base register. The two eigenvalues of \(\boldsymbol\sigma\cdot\boldsymbol J\) are \(j,-j-1\), giving the indicated involution. It commutes with common local rotations. A phased isotropic exchange realizes the same unitary, since one can choose its two total-spin eigenphases \(+i,-i\). At \(j=1/2\) this is \(i\,\mathrm{SWAP}\). In the Hamiltonian it is a single decorated nearest-link matrix with its adjoint on the reverse hop. A preferred circulation phase is a microscopic choice.

Write \(W=w_0 I-i\boldsymbol u\cdot\boldsymbol\sigma\). Compression of this edge subtracts the Hermitian part of \(\operatorname{tr}_{\rm color}[iR(W\otimes I)]/2\). The partial trace is \((iw_0 I+2\boldsymbol u\cdot\boldsymbol J)/(2j+1)\), giving the physical operator
\[
  J_{\rm tree}^\dagger V J_{\rm tree}
       ={w\over2}\left[I-{2\boldsymbol u\cdot\boldsymbol J\over 2j+1}\right].
\]
The notation \(J_{\rm tree}\) here denotes the embedding of the strong ground space. The Schur error bound in the previous section applies with this operator and the uniform gap above the \(2j+1\) retained states. The calibrated leading response is odd under \(W\mapsto W^{-1}\); its zero-flux baseline is independent of the spin state and \(j\). No spatial direction or plaquette curvature is used in the hopping controls. For smooth links the oriented part of the compressed energy is \(O(wa^2)\) per site. With \(w=O(a)\) and \(\Delta=a^{-4}\), even the uniform uncalibrated absolute Schur error \(O(w^2/\Delta)\) sums to \(O(a^3)\) over a fixed three-dimensional region.

For a coherent rod with \(\langle\boldsymbol J\rangle=j n\), the directed component carries factor \(2j/(2j+1)\) and its transverse rms fluctuation is proportional to \(\sqrt{j/2}/(2j+1)\). An unconstrained marker instead minimizes by aligning with \(\boldsymbol u\) to this order; that gives a magnitude. The interaction alone does not select a prescribed tetrad, its neighboring correlations, or a physical gravitational vacuum. In the explicit 32-state spin-half test the flux vector was \((0.420926,-0.053160,0.255473)\). The actual low-level splitting was \(0.0543541\), against \(0.0544774\) from the compressed spin coupling.

A simpler classical rod comparator illustrates the same distinction. Given a covariant unit vector \(n\), multiply the arriving edge by \(R_n^\dagger\) with \(R_n=-i n\cdot\sigma\). The previous scalar secular equation then uses \(1-\operatorname{Re}\operatorname{tr}(R_n^\dagger W)/2=1-n\cdot\boldsymbol u\). Every direction has the same flat energy. To encode a bounded length \(0\le\alpha\le1\) with a common flat calibration, use two equal-rate unit directions \(n_\pm=\alpha n\pm\sqrt{1-\alpha^2}\,m\), where \(m\perp n\) is another supplied local rod. Averaging their ground energies gives the linear coefficient for \(\alpha n\). In the finite test the common flat cost was \(0.08292266\) throughout, and relative slopes \(0.150,0.435,0.645\) matched the three prepared lengths. This variant explicitly supplies the oriented rods.
