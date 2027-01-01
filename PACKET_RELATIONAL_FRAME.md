# A shape comparison from the packet vacuum's own rod and noise coordinates

Two original vacuum observables supply a spatial frame and a test direction. The three side-port families carry the spatial rod centers. The spatial port with a purely timelike first rod carries an isotropic, centered spatial fluctuation in its Hermitian coordinates. Exchanging **directions expressed in the measured rod frames** gives an autonomous, bounded comparison. Its ground-energy response determines the invariant metric on unimodular shapes, up to an overall time unit. The calculation also identifies an added physical interaction: the separate pin Hamiltonians have no such exchange. The direction comparison loses all information about the rate or sign of volume evolution.

## Local frame estimate in the original tagged vacuum

Use fixed quantum of action, time gauge, zero shift and zero temporal connection. Keep the original unsqueezed width and tag weight \(w=a^2\). In the Hermitian spatial Pauli coordinates of a side port, one column of its actual tag's observed center is \(\sqrt2 E_i\), where \(E_i\) is the \(i\)-th physical rod in a common internal orthonormal frame. Its Born noise is \({\cal N}(0,I_3/2)\). All active momenta are in the anti-Hermitian coordinates, so each of these Hermitian amplitudes can be taken real. The side ports have identity side holonomy even with nonzero prescribed spatial links. For an independent spatial port with timelike first rod, the three Hermitian spatial coordinates \(Z\) have **zero** center and independent variance \(1/2\) each in its pinned state. Its true gapped ground differs by \(O(a^6)\) in norm on smooth loops. The product of these errors across fixed volume vanishes. [Original port Hamiltonian](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

Take a physical block of side \(\ell=a^\nu\), \(0<\nu<1/3\). Conditional on the active tags from each side family, form \(A_i\) by averaging its observed three-vectors and dividing by \(\sqrt2\); \(A\) has these three columns. For constant geometry and tag counts \(m_i>0\), the independent columns obey
\[
 A_i=E_i+\frac{G_i}{2\sqrt{m_i}},\qquad G_i\sim{\cal N}(0,I_3).
\]
The mean counts are \(\mu_a\asymp\ell^3/a\to\infty\). Binomial concentration makes a missing family or missing independent spatial tag exponentially unlikely in \(\mu_a\). The first available spatial tag in a fixed site ordering supplies \(Z\). For a Lipschitz coframe the deterministic bias in the mean rods is \(O(\ell)\), and the random root-mean-square error is \(O(\mu_a^{-1/2})\). A tag-controlled register operation computes \(A\) from the commuting raw coordinates. Keeping the other linear combinations is a reversible change of coordinates; a classical lab estimate of the metric is unnecessary.

This operation is local in physical distance and mesoscopic in site count. Two different fixed coframes on \(M\) original cells have tagged ground overlaps bounded below by \((1-2w)^{JM}\) at vanishing connection, with \(J\) the fixed number of port families. A bounded readout with operator norm one has expectation difference at most \(2\sqrt{1-(1-2w)^{2JM}}\). In particular a fixed number of sites cannot discriminate these finite shape changes in the refinement limit. Consistent two-coframe discrimination requires \(Mw\to\infty\). In the finite-intensity squeezed variant \(w=a^3\), a shrinking block is empty with probability tending to one; the same frame-estimation construction then fails.

## A bounded physical exchange

Let \(r\in S^2\) be the direction of \(Z\). The native spatial Gaussian factors into a radial state and the constant angular state, with measure \(d\Omega/(4\pi)\). For an invertible matrix \(A\), expressing a lab ray in rod coordinates sends \(r\) to \(A^{-1}r/\|A^{-1}r\|\), preserving the radial register. The angular Jacobian of \(r\mapsto Mr/\|Mr\|\) is \(|\det M|/\|Mr\|^3\), as follows by comparing the volume in two infinitesimal solid-angle cones. The associated unitary half-density transformation takes the constant angular state to
\[
 \psi_A(n)=\frac{|\det A|^{1/2}}{\|An\|^{3/2}},\qquad
 p_A(n)=|\psi_A(n)|^2.
\]
Thus the measured frame can prepare a centered angular distribution whose shape depends only on \(A^TA\). Multiplying \(A\) by any positive scalar leaves the state unchanged. Its construction uses only rays and observed rods.

On two compared blocks with measured frames \(A,B\), keep both frames and all radial data fixed. Exchanging the directions in rod coordinates amounts, in raw lab directions, to
\[
 (r,s)\longmapsto
 \left(\frac{A B^{-1}s}{\|A B^{-1}s\|},
       \frac{B A^{-1}r}{\|B A^{-1}r\|}\right).
\]
This is an involution, determined on rays by preserving the components of the incoming directions in their respective measured frames. Implement its unitary half-density pullback with no extra phase and call it \(S_{\rm rel}\). It is self-adjoint of norm one, including in the direct integral over the observed frames. Singular \(A\) has measure zero on complete patterns; on missing patterns set the exchange to the identity. The finite-cutoff interaction \(J(I-S_{\rm rel})/2\), \(J>0\), is positive, bounded and time independent. No coframe parameters appear in its definition. It is a choice of what the microscopic receiver exchanges.

If \(\rho_E=\mathbb E_A|\psi_A\rangle\langle\psi_A|\) on complete patterns, the mean swap between independent blocks has value \(\operatorname{tr}(\rho_E\rho_F)\) there. The bounded contribution of missing patterns vanishes in the stated limit. For the sum of the original two block Hamiltonians with nondegenerate product ground and gap \(\Delta'\asymp a^{-4}\), a bounded perturbation gives the actual lowest energy change
\[
 \delta E_0=\tfrac J2(1-\langle S_{\rm rel}\rangle_0)
             +O(J^2/\Delta')
\]
at fixed \(J\). For example, decompose into the unperturbed ground and its complement and use the Schur complement; the squared off-diagonal norm is at most \(J^2\), and the complement is at least \(\Delta'-J\) above the perturbed energy. For a smooth, nonsingular background the limiting exchange is
\[
 K_{\rm dir}(E,F)=\left[\int_{S^2}\psi_E(n)\psi_F(n)
                                      \frac{d\Omega}{4\pi}\right]^2 .
\]
For constant backgrounds the limit also holds with two derivatives on compact nonsingular frame sets. To verify this, convolve the state projector in the observed mean rods with the column Gaussians above. On a compact neighborhood away from singular matrices, the projector has uniformly bounded first four derivatives in trace norm. Differentiate this part of the convolution and use Gaussian concentration. On its complement differentiate the Gaussian density instead; its polynomial derivative factors multiply an exponentially small tail. The binomial count tails obey the same bound. This permits extracting the limiting local comparison metric. It does not by itself justify taking an arbitrary number of independent clock copies simultaneously with the frame-estimation limit.

## Shape metric, sign and an inverse-noise obstruction

The direction transformation is a representation of invertible frame changes, and its Born return is invariant under common right multiplication \(E,F\mapsto EL,FL\). Set \(Q=E^TE\). At \(Q=I\), along \(Q(t)=e^{tU}\) with \(U\) symmetric traceless, the logarithmic density derivative is \(-3 n^TUn/2\). The fourth moment of a uniform unit vector is \(\mathbb E[n_i n_j n_k n_l]=(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/15\). It follows that
\[
 {\cal I}(U,V)=\frac3{10}\operatorname{tr}(UV),\qquad
 -\log K_{\rm dir}(I,e^{tU/2})=\frac{3t^2}{40}\operatorname{tr}(U^2)+O(t^3).
\]
Congruence transports this coefficient to \(\tfrac3{10}\operatorname{tr}(Q^{-1}dQ\,Q^{-1}dQ)\) for every unimodular background. With one overall time unit fixed by a flat wave, this yields the shape metric of the independent spatial stiffness and the common-cone test. Shape was obtained from an actual residual and the positive exchange; the coefficient \(3/10\) was calculated directly on the sphere. The dynamical choice that uses this exchange as the shape clock remains explicit.

There is a distinct Cartesian version: the full \(Z=A Y\) change of variables on the same Gaussian gives a conditional wavefunction proportional to \(|\det A|^{1/2}e^{-|AY|^2/2}\). A determinant-normalized \(A/|\det A|^{1/3}\) would produce a unimodular Cartesian mark. This formula is well defined as a unitary on the joint frame and residual. Its \(Y\) second moment generally diverges at **every finite sample count**. Near a regular rank-two matrix the two larger singular values stay bounded above and below, while the smallest behaves as \(|t|\) in a transverse determinant coordinate. The normalized conditional mean square then grows at least as \(c|t|^{-4/3}\). The full-support Gaussian matrix estimate has positive density there. The divergent integral survives even if the true coframe is very well conditioned. The bounded ray exchange avoids this inverse-moment problem.

Finally, the full states after the same parameter-independent coordinate transformation keep exactly their original inner products. Comparing the entire measured frames and residuals together thus retains the original laboratory rod fidelity. The reduced ray exchange is operationally different. It has identically zero volume response under common isotropic dilation of each frame. A positive symmetric comparison from any additional real residual has a nonnegative quadratic rate. This construction supplies no spontaneous choice of the negative volume-clock orientation.

The [finite-dimensional quadrature and finite-tag checks](scripts/tensor_packet_relational_frame.py) give a raw-frame swap return of \(0.896898416\), equal to the angular-state calculation. Three finite backgrounds gave Fisher coefficients \(0.29999997,\ 0.29999997,\ 0.29999996\). In blocks shrinking as \(a^{1/6}\), increasing the mean occupancy from \(16\) to \(256\) moved the ensemble return from \(0.83541\) to \(0.87275\pm0.00099\), against the limiting \(0.87497\).

## A statistics-dependent volume orientation

The native isotropic noise also contains an independent radial wave in \(L^2(\mathbb R_+,r^2dr)\). From the observed rods form the length scale \(s_A=|\det A|^{1/3}\), the edge of a cube with the same volume. Expressing a radius in those units dilates its normalized wave to \(\phi_s(r)\propto s^{3/2}\exp(-s^2r^2/2)\). Its squared overlap is
\[
 |\langle\phi_s,\phi_t\rangle|^2
       =\left(\frac{2st}{s^2+t^2}\right)^3
       =\operatorname{sech}^3[(\tau_A-\tau_B)/3],\qquad
 \tau_A=\log|\det A|.
\]
This uses finite overlaps only. The directions and radii of the raw isotropic noise are independent. Assigning them to distinct mobile particle species is a further hypothesis.

One can obtain opposite *Hamiltonian exchange coefficients* with the same positive onsite repulsion \(U\) and the same hopping magnitude \(t>0\). Consider a two-site, two-particle Hubbard Hamiltonian with arbitrary internal mark space. Hopping transports the internal mark unitarily between the measured frames, and double occupancy costs \(U\). A local unitary removes that transport on this one bond. It reappears as the relational swap \(S_{\rm rel}\) on returning to the lab coordinates. This is a use of superexchange in two-site lattice models. [Duan, Demler and Lukin](https://arxiv.org/abs/cond-mat/0210564)

In the physical sector that at \(t=0\) has one particle on each site, exchange-symmetric internal states allow a symmetric double-occupancy orbital for bosons, and exchange-antisymmetric internal states allow it for fermions. For each such internal vector the separated orbital and symmetric double occupancy have orbital Hamiltonian
\[
 \begin{pmatrix}0&-2t\\-2t&U\end{pmatrix},
 \qquad E_*=(U-\sqrt{U^2+16t^2})/2<0.
\]
The forbidden internal sector has separated orbital energy zero exactly. Other orbitals have energies at least \(U\). Map the original separated sector onto its exact dressed lower band by the polar part of the lower spectral projection. The two effective generators there are
\[
 H_{\rm boson}=E_*I+|E_*|(I-S_{\rm rel})/2,\qquad
 H_{\rm fermion}=-|E_*|(I-S_{\rm rel})/2.
\]
This identity holds on all internal superpositions; the two-body Hilbert space is positive and the generators are bounded below. In a pair of prescribed local mark states the expectation of the swap is their squared overlap. Thus an angular bosonic clock and a radial fermionic clock give opposite comparison signs without placing a minus sign in either microscopic hopping Hamiltonian. The sign is conditional on the statistics assignments. The fermionic equal-mark state belongs to the zero-energy sector; its antisymmetric competitors have the lower energy \(E_*\).

There is also a sign test using true fermionic ground energies with pinned local marks. At each site give the occupied radial mark internal energy \(0\) and its orthogonal complement energy \(\Delta\). Use real identity hopping \(-t\), where \(0<t<\Delta/2\). For two real pinned marks of overlap \(c\), put \(A_0=\Delta^2/4+t^2\). The one- and two-fermion ground energies are
\[
 E_1(c)=\Delta/2-\sqrt{A_0+\Delta t c},\qquad
 E_2(c)=\Delta-\sqrt{A_0+\Delta t c}-\sqrt{A_0-\Delta t c}.
\]
Indeed, subtract \(\Delta/2\) in the one-particle site and two-mark block and square: the eigenvalues of its square are \(A_0\pm\Delta t c\). On the two-mark span the centered spectrum has opposite pairs, by a site sign combined with the internal matrix that anticommutes with the real centered pins. Outside that span the one-particle energies are \(\Delta\pm t\). The two fermions occupy the two lowest orbitals. Relative to matched marks, \(E_1(c)-E_1(1)>0\) and \(E_2(c)-E_2(1)<0\) for \(c<1\). Pauli blocking suppresses the energy lowering at coincident pins. In this second model the ratio of the two small-mismatch stiffness magnitudes is \(4t/(\Delta-2t)\); the sign alone determines no universal rate.

The direct three-internal-state Hubbard diagonalization at \(U=2.7,t=0.43\) gives swap coefficients \(-0.1253281,+0.1253281\) for bosons and fermions, with norm errors below \(7\times10^{-16}\) after exact dressing. In the pinned model at \(\Delta=3,t=0.41,c=0.81\), the one- and two-fermion ground energy changes are \(+0.0621905,-0.0402021\). Neither model identifies a homogeneous volume momentum with its physically propagating clock generator. A signed exchange on marks, a ground-energy response to external labels, and the negative volume kinetic operator in a gravitational constraint require separate identifications. [Direct two-particle checks](scripts/tensor_packet_relational_frame.py)

There is a rate test if one adopts the earlier normalized high-copy Markov interpretation of the two returns, independently of the exchange calculation. Locally a kernel with exponent \(-n c\,|\delta|^2\) gives diffusion coefficient \(1/(4c)\) on the \(n\)-scaled time. The angular shape and radial volume exponents are \(3\operatorname{tr}(U^2)/40\) and \((\delta\tau)^2/6\) per mark. Equal counts therefore predict magnitudes \(10/3\) and \(3/2\). Normalizing shape to \(2\) gives volume \(0.9\), while the homogeneous boost measurement gives \(0.75\). Matching that rate requires a ratio of volume to shape counts of \(6/5\) at fixed gain. The equal-count proposal fails this test. The exchange calculations supply no microscopic selection of the required rate or of statistics for gravitational degrees of freedom.

## The homogeneous rate from one flag mark and the actual boost ports

The two-rate ambiguity of the return clock can be avoided for a coded homogeneous wavefunction. The spectral seed requires a single active eight-real-coordinate Gaussian. The temporal ports supply a phase, and the spatial ports supply its dispersion. In this construction all five shear directions and log volume share that dispersion. The only time orientation chosen is the one giving positive shear energy. Here the spatial torus has unit volume and the quantum of action is one.

**The physical spectral variables.** Use a reference spatial packet with standard unit rods. Its plane-wave factor is known in this reference state and can be removed by a fixed phase operation. The two spatial three-vectors in its Hermitian and anti-Hermitian parts are independent centered isotropic Gaussians. Gram–Schmidt gives a Haar orthonormal frame \(k\). Only its flag matters: discard the four orientation-preserving diagonal sign choices \(M\). The second vector's projection onto the first unit vector is a centered Gaussian independent of \(k\). Together with the two trace coordinates after subtracting the reference center, it gives three independent Gaussian variables \(p_i\). The two remaining radial variables factor out. This follows by conditioning on the first direction and taking parallel and perpendicular components of the second Gaussian. One may select \(p_1>p_2>p_3\) with probability \(1/6\); equality has probability zero. A reference block with many original tags can furnish one active mark. The resulting positive Gaussian amplitude is denoted \(\chi(p)\).

**The boost determined by the measured phase.** Let \(E\) have the three physical rod columns, \(v=\det E>0,\ \tau=\log v\), and \(A=\operatorname{cof}E=vE^{-T}\) be the area matrix. Changing the internal spatial frame acts by a common left rotation. For any flag write
\[
 A k=F R,\qquad F\in SO(3),\quad R_{ii}>0,\qquad
 H_i(A,k)=\log R_{ii},\qquad \rho=(1,0,-1).
\]
This is ordinary QR decomposition with positive diagonal. Its flag map \(k\mapsto F\) has Jacobian \(e^{-2\rho\cdot H}\) in Haar measure. Indeed, for an input tangent \(k\Omega\), the strictly lower entries of \(R\Omega R^{-1}\) are the independent lower entries of the output tangent \(F^TdF\). On that three-dimensional space the determinant is \(\prod_{i>j}R_{ii}/R_{jj}\) by triangularity, giving the claimed expression. Pullback with the half-density Jacobian on the actual flag register now gives \(e^{-\rho\cdot H}\) from its uniform angular vacuum.

The gradient of \(p\cdot H\) with respect to \(A\) fixes all three spatial boost columns:
\[
 b=F\,\mathrm{diag}(p)\,R^{-T}k^T,\qquad
 d(p\cdot H)=\operatorname{tr}(b^TdA),\qquad
 bA^T=F\,\mathrm{diag}(p)\,F^T .
\]
The derivative follows by taking the diagonal of \(F^T dA\,kR^{-1}\); \(F^TdF\) has zero diagonal. The last identity verifies the spatial rotation constraint for these momenta and fixes their three invariant eigenvalues.

The original carried temporal pins give the Berry one-form \(-\operatorname{tr}(A^Tdb)+o(1)\) over the torus. Each link is \(\exp(a b_i\cdot\sigma/2)\); the tag weight \(a^2\) and the \(a^{-3}\) cells give the finite coefficient. For fixed-axis boosts this formula is exact at finite spacing. Start at \(A=I,b=0\); ramp the boosts to their gradient values; move to the desired area with the boosts following that gradient; ramp them to zero; return the rods to the reference with zero boosts. Integration by parts on this closed path leaves precisely \(p\cdot H(A,k)\) in the small-spacing limit. For diagonal \(A\) and aligned flag this is \(\sum_i p_i\log A_i\) and the two endpoint ramps cancel exactly. The true temporal pins are gapped and have zero instantaneous lower energy. On compact sets of controls the path can be taken adiabatically. Thus the reference returns to the same temporal ground while its spectral mark receives the phase. The prepared amplitude at a geometry label is
\[
 \chi(p)\exp[(-\rho+i p)\cdot H(A,k)] .
\]
The flag transformation, boost path and tag access are specified controls. The bare time-independent pins do not generate that preparation on their own.

**The dispersion from a single orientation of spatial curvature.** With densitized unit lapse the physical time rod has length \(v\). The signed boost curvature tested by the three spatial pins before choosing the wave orientation is
\[
 v\sum_{\mathrm{cyclic}} E_k\cdot(b_i\times b_j)
 =\langle\operatorname{cof}A,\operatorname{cof} b\rangle_{\rm Frob}
 =e_2(bA^T)=\sum_{i<j}p_i p_j .
\]
Here \(e_2\) is the second elementary symmetric polynomial, and the middle identity follows from the two-by-two minors. This result holds at every area, including nondiagonal ones. Reversing the common orientation of the three loops sets the signed energy \(\epsilon(p)=-\sum_{i<j}p_i p_j\), with positive shear orientation. Once the phase state has been encoded, the same multiplication can be implemented by the genuine spatial Hamiltonian at common reference rods with diagonal boost controls \(p_i\). The true sum of lower energies tends pointwise to \(\epsilon(p)\). On compact \(p\) its true product ground is within \(O(a^3)\) in norm of the fixed product of bare pins, by the smooth-loop estimate per cell. The bounded phase factors and unitarity extend convergence of the coded time evolution to every square-integrable spectral wave by truncating in \(p\). This argument uses actual lower levels and does not reverse the sign of the entire fast Hamiltonian.

**Geometry wavefunction and ordering.** Decompose \(Q=v^{-2/3}E^TE\), \(\det Q=1\). A symmetric area representative is \(A=e^{2\tau/3}Q^{-1/2}\). The prepared functions without \(\chi\) are the Helgason plane waves of \(SL(3,\mathbb R)/SO(3)\), with an ordinary Fourier factor \(e^{2i\tau\sum p_i/3}\) for volume. Use the invariant shape volume and \(d\tau\). The Fourier–Plancherel theorem on one Weyl chamber diagonalizes the shape Laplacian, with spectral measure proportional to \(|c(p_{\rm tf})|^{-2}dp\,dk\), where \(p_{\rm tf}=p-(\sum_i p_i)\mathbf1/3\). One may take the transform or its complex conjugate convention consistently. The transform from superpositions of the actual prepared vectors multiplies that transform by \(\chi\). Its polar isometry removes the positive spectral weight, including the change to ordinary \(dp\,dk\): the extra multiplier relative to the unitary transform is a positive multiple of \(\chi|c|\), positive and finite almost everywhere. Multiplication by \(\epsilon(p)\) commutes with it. This use of polar synthesis is a Hilbert-space identification. It does not assert that an inverse unbounded weight can be applied as a deterministic laboratory gate. [Helgason's Fourier–Plancherel theorem](https://www.numdam.org/item/AST_1985__S131__151_0.pdf)

The eigenvalue normalization can be checked directly. On the shape metric \(\operatorname{tr}[(Q^{-1}dQ)^2]\), at the identity set \(Q(t)=\exp(tS)\) for traceless unit symmetric tangents \(S\) and take \(k=I\). The sum of the first \(j\) QR logarithms is half the log determinant of the first \(j\) principal minor of \(e^{-tS}\). The first derivative gives \(-\tfrac12\sum_{i\le j}S_{ii}\); the second gives \(\tfrac12\sum_{i\le j,l>j} S_{il}^2\). Summing an orthonormal basis of five tangents yields \(\Delta H_i=\rho_i/2\) and \(\nabla H_i\cdot\nabla H_j=(\delta_{ij}-1/3)/4\). The QR cocycle and congruence transfer the result to any shape and rotated flag. Consequently the prepared plane wave has shape eigenvalue \(-(|p_{\rm tf}|^2+|\rho|^2)/4\) and volume momentum \(p_\tau=2\sum p_i/3\). The actual spectral dispersion
\[
 \epsilon(p)=\tfrac12|p_{\rm tf}|^2-\tfrac13(\textstyle\sum p_i)^2
\]
therefore transports to
\[
 -2\Delta_{SL(3)/SO(3)}+\tfrac34\,\partial_\tau^2-1 .
\]
The relative kinetic magnitude \(3/8\) is fixed in this homogeneous wave representation by the temporal Berry and spatial commutator measurements. The constant \(-1=-|\rho|^2/2\) is a measured-dispersion versus invariant-Laplacian ordering offset. It would matter if this operator were imposed as a zero constraint. Choosing the opposite time direction changes the sign of all three terms together.

The construction uses an area path, a full-flag comparison, polar synthesis, a common residual acting on the homogeneous ports and densitized lapse. It establishes a propagator in this encoded homogeneous Hilbert space. It does not prove that the unmodified microscopic dynamics selects that code, that the encoded geometry always equals the instantaneous physical rods, or that different local clocks obey the hypersurface-deformation algebra. [Finite true-port energies, closed Berry loop, five-direction geodesic operator and propagated wave checks](scripts/tensor_packet_flag_kinetic.py)
