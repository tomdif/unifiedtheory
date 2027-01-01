# What two microscopic matter probes exchange

Two plaquette transition frequencies on the native spin register have a measurable mixed energy shift. A freely moving massive scalar in the same spatial coframe also couples to the two radiative polarizations. For an elastic transfer between slowly moving scalar particles the radiative contribution has zero Newtonian residue. This gives two independently accessible matrix elements, one sensitive to shear and one sensitive to rest energy. [Finite quantum and lattice checks](scripts/tensor_physical_source_exchange.py)

## Two internal transitions on the native spin carrier

Use the two-site finite spin Hamiltonian, its unique ground state \(|0\rangle\), and the local shear \(q_i=(Q_{xx,i}-Q_{zz,i})/\sqrt2\). At distinct sites attach a copy of the repository's three-character SU(2) plaquette with physical matter energy unit \(E_i\). Its positive Hamiltonian is \(E_i W(g_iq_i)\), where
\[
 W(u)=(1+e^u)D/2+e^{-u}M, \qquad \tau=-W'(0)=M-D/2 .
\]
Here \(D_{jj}=j(j+1)\) and \(M\) has diagonal one and neighboring entries \(-1/2\). A transition \(0\to n\) has gap \(E_i(e_n-e_0)\) and independently measured generalized force \(t_{i,n}=E_i(\tau_{nn}-\tau_{00})\). For the first two transitions the respective pairs in units of \(E_i\) are \((1.10849905,0.31070241)\) and \((2.46236964,0.00359976)\). [Original oriented plaquette](TENSOR_WAVE_VOLUME_LIMIT.md#an-interacting-shear-with-an-exact-static-susceptibility)

For nondegenerate unperturbed product levels let \(\mathcal E_{ij}\) be the continued levels with the spin initially in its ground state. The connected transition shift is
\[
 \left.\partial_{g_A}\partial_{g_B}
  (\mathcal E_{nm}-\mathcal E_{n0}-\mathcal E_{0m}+\mathcal E_{00})\right|_0
 =-t_{A,n}t_{B,m}\chi_{AB},\qquad
 \chi_{AB}=2\operatorname{Re}\sum_{r>0}
 \frac{\langle0|q_A|r\rangle\langle r|q_B|0\rangle}{E_r-E_0}.
\]
Each of the two perturbations acts on a different plaquette. For a mixed term to return to its initial product level it must preserve both internal levels separately, leaving only intermediate spin excitations. There is no mixed derivative of the bare matter Hamiltonian. This proves the formula for the actual joint Hamiltonian, including both exponentials. At capacity one, with distinct matter units 0.251 and 0.379, the spin cross susceptibility is 0.398520196. Direct diagonalization of the 441-state coupled Hamiltonian gives the connected mixed derivative \(-0.003659759\) for the two first transitions, agreeing with the spectral formula to the printed precision. The infrared field calculation below uses the established large-capacity radiative sector as a separate limit.

## Tensor and distance dependence of the exchange

Let \(a_0\) be the physical lattice spacing. Express the oscillator Hamiltonian with dimensionless canonical pairs as
\[
 H_s=\tfrac12 A\sum P^2+\tfrac12B Q^T K Q,\qquad [Q_j,P_k]=i\delta_{jk},
\]
where \(A,B\) have units of energy. On each of the two radiative polarizations, \(K(a_0 k)=a_0^2|k|^2+O(|a_0 k|^3)\) in the established ordered limit. The normalized local-to-local retarded kernel in momentum space is obtained from the inverse of \(BK-\hbar^2(\omega+i0)^2/A\). The mode sum gives an additional \(a_0^3\) when using physical wave vector and integrated point sources. The leading long-wavelength kernel becomes
\[
 \chi^{QQ}(k,\omega)=\frac{a_0}{B}\,
 \frac{\Pi(\hat k)}{|k|^2-(\omega+i0)^2/c_T^2},\qquad
 c_T=a_0\sqrt{AB}/\hbar .
\]
This expression specifies the leading pole and residue. It drops lattice corrections and the finite-volume infrared regulator. The value at \(k=0\) is excluded. [Microscopic derivation and order of limits](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md)

For symmetric trace-free tensors \(U,V\), the static continuum inverse of \(U:\Pi:V/|k|^2\) at separation \(rn\), \(|n|=1\), is
\[
 \frac{1}{4\pi r}\left[
 \frac{U:V}{8}+\frac34 n^TUVn+
 \frac3{16}(n^TUn)(n^TVn)\right].
\]
Indeed \(P=I-\hat k\hat k^T\) gives \(\Pi V=PVP-P\operatorname{tr}(PV)/2\). After radial inversion the angular coefficient is its mean contracted with \(U\) around the unit circle perpendicular to \(n\). One can justify the radial integral by an exponential regulator, yielding a delta function in \(n\cdot\hat k\). The second and fourth moments of the uniform circle give the displayed polynomial. Two parallel plaquette readouts of the single shear \(U=V=\operatorname{diag}(1,0,-1)/\sqrt2\) give coefficients \(19/32,1/8,19/32\) along the three principal axes. The test evaluates the angular integral independently for twenty tensor pairs. This continuum result applies in the infrared scaling of smooth separated sources. Extending the physical plaquette to all unit-determinant metric strains also gives a simple static cancellation. The flat first variation of an \(xy\) face is \(D(h_{xx}+h_{yy})/2+M h_{zz}=\tau h_{zz}\), where the second equality uses \(\operatorname{tr}h=0\). Identical excitations on three co-located cyclic face copies have strictly positive total gap and zero net first variation.

## A mobile particle with nonzero energy density

Take two distinguishable species of the massive scalar already used as positive coframe probes. In \(\hbar=c_{\rm scalar}=1\) units their flat positive frequency obeys
\[
 E(p)^2=m^2+\sum_i|\hat D_i(p)|^2,\qquad
 \hat D_i(p)=(e^{ia_0p_i}-1)/a_0 .
\]
The mass and kinetic terms have vanishing first derivative on any unimodular TT coframe. The spatial operator there is exactly \(\sum_{ij}D_i^\dagger q^{ij}D_j\). Its first variation in a physical strain \(h\) is \(-\sum D_i^\dagger h_{ij}D_j\). Between one-particle states the resulting Hamiltonian matrix element contains the factor \(1/(2\sqrt{E'E})\). For the on-axis elastic transfers below it follows either by canonical oscillator expansion or by differentiating the positive square root between states of equal energy. [Coframe scalar operator](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

Give particle A momentum \((p,0,-k/2)\to(p,0,k/2)\), and B the opposite longitudinal transfer. Choose the transverse momentum of B along either \(x\) or \(y\). Both exchanges are elastic, so the transferred frequency is exactly zero. The two propagating TT strains at axial transfer have entries only in the transverse plane. A particle at \(p=0\) therefore has exactly zero vertex at every spacing and volume permitting the transfer. On an \(x\)-directed transverse momentum the normalized plus-polarization stress is \(|\hat D_x(p)|^2/(\sqrt2 E_A)\) and the cross-polarization stress is zero. Interchanging \(x,y\) reverses the plus sign. The corresponding elastic TT numerators are
\[
 \pm \frac{|\hat D_x(p_A)|^2|\hat D_j(p_B)|^2}{2E_A E_B}.
\]
Here \(j=x,y\) labels the transverse axis of B. The exact zero follows from transversality alone. Quoted products for moving particles use the canonical sum over the two polarizations. A general microscopic spring can split their inverse propagators away from zero momentum. For sufficiently long waves the established isotropic leading pole applies.

An independent static lapse multiplies the scalar kinetic and mass densities at sites and its gradient density at bond midpoints. For the purely longitudinal elastic transfer the matrix element of its normalized Fourier mode is exactly
\[
 \rho_{p'p}=\frac{E^2+m^2-|\hat D_z(k/2)|^2}{2E}=\frac{m^2}{E}.
\]
The midpoint phase cancels the relative forward-difference phase. This gives a nonzero density already at finite momentum and tends to the independently measured rest energy as \(k\to0\). Direct real-space coframe and lapse variations on a \(12^3\) lattice give TT products \(0,+0.129152262,-0.129152262\) and density 0.554425853 on the zero-TT channel. No change of radius, wave normalization, or finite value of the common spin speed changes this exact zero.

## Radiative strength versus the Newtonian calibration

Take the measured small coframe to be \(E_{\rm rod}=\exp(\eta Q)\), so \(h_{ij}=2\eta Q_{ij}\). Define integrated matter stresses by \(\delta H=-h_{ij}T^{ij}/2\). This identifies the single-shear plaquette control as \(g=\sqrt2\eta\), because its physical metric path is \(h=u\operatorname{diag}(1,0,-1)\). With this calibration the pole between integrated spatial stresses has coefficient \(\eta^2a_0/B\). In the Einstein convention the static energy between two conserved sources has kernel \(-8\pi G(T_A^{\mu\nu}T_{B,\mu\nu}-T_A T_B/2)/(c^4 |k|^2)\). Taking both sources spatially transverse and traceless thus defines a radiative value
\[
 G_{\rm TT}=\frac{c^4\eta^2a_0}{8\pi B}.
\]
Here \(c=c_T\) is required for comparison with a relativistic spin field. Agreement with the independent physical speed of matter is a further condition. A fixed positive physical mesh with finite nonzero coframe gain and stiffness gives a finite dimensionful coefficient in the infrared Taylor response. The original proof takes the small-gain Taylor coefficient at each fixed mesh and finite volume before the spin-capacity and wavelength limits. Promoting it to a fixed nonzero-gain interacting pole throughout the volume limit requires independent estimates, including control of the matter contribution to the spring. Keeping \(B\) fixed while sending the measured \(\eta\) to zero suppresses this strength.

For the freely moving probes at rest the Einstein numerator tends to \(m_A m_B c^4/2\), giving static energy \(-G m_A m_B/r\). The measured TT contribution just derived has vanishing residue there. A physical lapse or a direct energy-density interaction would have to supply the missing pole with the same measured normalization. A constraint mechanism must also reproduce interactions involving momentum density. These are additional dynamical tests in the microscopic Hamiltonian. The zero proved here pertains to tree exchange of this spatial TT branch and its specified coframe couplings. [Hamiltonian decomposition for traceful sources](TRACEFUL_TENSOR_STIFFNESS.md) · [Weinberg on direct current interactions with physical helicities](https://doi.org/10.1103/PhysRev.138.B988)

## The local spin clock has an infrared sum rule

The original spin clock advances the system with \(H[N]=\sum_x N_x h_x\). The multiplier \(N_x\) is external. The apparatus supplies the operator \(h_x\), so one possible reciprocal coupling would have a test body's density drive \(h_x\) through a finite local gain. The following bound tests the scalar pole that such a coupling could obtain from the vacuum. It applies even when the spin Hamiltonian has interactions and its short-distance ground state is unknown. [Original clock and local energies, §154](TENSOR_PACKET_SELF_GRAVITY.md#154-local-time-advances-on-a-single-sheared-spin-background)

Fix the physical lattice spacing, a finite spin capacity, finite local interaction strengths and a stationary ground state. On a periodic lattice of \(V\) sites set \(h_k=V^{-1/2}\sum_x e^{ikx}h_x\). For positive excitation energies \(\Delta_n\), write \(m_s(k)=\sum_{n,\pm}\Delta_n^s|\langle n|h_{\pm k}|\Omega\rangle|^2\). The inverse first moment gives the symmetrized static susceptibility when the usual ground-level derivative exists. The first moment obeys
\[
 m_1(k)=\langle[h_{-k},[H,h_k]]\rangle
            \le C_R |k|^2,\qquad
 C_R=\frac1{2V}\sum_{x,y}d(x,y)^2
                   \big\|[h_x,[H,h_y]]\big\|_{\rm op}.
\]
Indeed the spectral identity holds by inserting eigenstates. The real array \(\langle[h_x,[H,h_y]]\rangle\) is symmetric because the expectation of a commutator with \(H\) vanishes. Its total sum is zero since \(\sum h_x=H\). Subtracting one from the Fourier cosine and using the minimum periodic displacement gives the bound. Only finitely many relative positions contribute to the local double commutator, making \(C_R\) volume-uniform at fixed regulator.

In any spectral band with \(\Delta_n\ge v_* |k|\), the contribution to \(m_{-1}\) is therefore at most \(C_R/v_*^2\). This includes the linear wave pole and its multiparticle sector when that threshold holds. A measurable static residue \(m_{-1}\ge D/|k|^2\) from the full clock would require at least three quarters of the inverse-moment weight to lie at excitation energies \(\Delta_n\le 2\sqrt{C_R/D}|k|^2\). This follows by applying Markov's inequality to \(\Delta_n^2\) in the normalized inverse-moment measure. A very soft channel, singular microscopic gains in a joint limit, a separate local observable, and constrained source sectors fall outside the exclusion. The bound concerns the energy generator itself, independently of its parity. At capacity two the directly computed staggered energy clock on the full 784-state carrier gives \(m_1(\pi)=0.339674767\) and \(m_{-1}(\pi)=0.036963742\), with the same first moment from the microscopic double commutator. This finite check tests the identity.

## A positive clock that gives attraction, and its independent gain

There is a different, explicit clock in §173. Its blank ground state has an additional hard-core qubit per site with number-preserving flip Hamiltonian \((J_c/\epsilon^2)\sum b_x^\dagger K_{xy}b_y\), \(K\) the dimensionless positive lattice Laplacian with an anchored boundary. A local positive matter energy is multiplied by the qubit rate \(1+\lambda(b_x+b_x^\dagger)/\epsilon+\lambda^2 n_x/\epsilon^2\). The off-diagonal rate connects the blank directly to one flip. At rest the weak source cross term is attractive, with magnitude \(2\lambda^2a_0/(J_c|k|^2)\) times the two integrated energy densities. The anchored fast-clock result also holds for extended compact bodies in terms of their separately dressed rest energies. It takes the fast limit before infinite volume. A positive bulk density in a different preparation can screen that construction. [Clock Hamiltonian and compact-body proof, §§173–174](TENSOR_PACKET_SELF_GRAVITY.md#173-inverse-distance-attraction-and-clock-redshift-from-virtual-spin-flips)

In the same physical units as the tensor measurement above, let \(R_{\rho\rho}\) be the attractive \(1/|k|^2\) coefficient divided by the measured energy-density product, and \(R_{\rm TT}\) its counterpart divided by the TT stress product. Their dimensionless comparison is
\[
 \frac{G_{\rm rest}}{G_{\rm TT}}
 =\frac{2R_{\rho\rho}}{R_{\rm TT}}
 =\frac{4\lambda^2B}{J_c\eta^2}.
\]
The factor of two is fixed by the Einstein numerator for pressureless sources. For number-conserving massive matter whose local energies annihilate its empty sector, *every* value of \(\lambda\) gives the same source-free spin-and-clock Hamiltonian restricted to that sector. It gives the same vacuum correlations of spin and clock operators that preserve the sector. The rest residue varies as \(\lambda^2\). An equality of these two calibrated strengths consequently requires extra information about the physical matter coupling. A matter vacuum with a local zero-point energy or vacuum pair creation need not have this invariance.

### Moving masses resolve the finite clock time

At each nonzero lattice wavevector \(q=a_0 k\) the blank-to-one-flip excitation has the exact energy \(e_c(q)=J_c\ell(q)/\epsilon^2\), \(\ell(q)=4\sum_i\sin^2(q_i/2)\). For two distinct mobile matter species, let \(z\) denote energy transferred from B to A and \(\rho_A,\rho_B\) the measured Fourier matrix elements of their local energies. The tree-level cross matrix element, with the volume factor stripped and away from real intermediate poles, is
\[
 -\frac{\lambda^2}{\epsilon^2}
  \left(\frac1{e_c+z}+\frac1{e_c-z}\right)
  \rho_A\rho_B
 =-\frac{2\lambda^2\rho_A\rho_B}{J_c\ell(q)}
       \frac1{1-(z/e_c(q))^2}.
\]
At each of the two insertions one species makes its required transition. The two possible time orders leave one virtual flip with the displayed intermediate energies. No higher-flip state can be reached by the first insertion. The diagonal rate term annihilates the blank. The same two-vertex formula works for the real scalar's one-particle transitions at zero coupling, since each insertion acts on a different species. A statement at finite coupling would also have to treat the scalar vacuum.

For a microscopic example with an exactly empty background, give two distinguishable mobile excitations the positive nearest-neighbor matter energy \(E(p)=\mu+t\ell(p)\) with \(\mu,t>0\). Split each positive bond term equally between its endpoints and put the rest term on its site. For axial momenta the normalized energy-density transition is \(\rho(p',p)=\mu+4t\cos[(p'-p)/2]\sin(p'/2)\sin(p/2)\). Take initial momenta \(p,p+q\) and final momenta \(p+q,p\) for A and B. Total energy is conserved exactly. A symmetric pair with \(p=-q/2\) has \(z=0\). In the moving pair with small fixed \(p\) and group velocity \(v\ne0\), \(z=vq+O(q^2)\) in lattice units. At fixed \(\epsilon>0\) the multiplier relative to the zero-transfer-frequency kernel is \(O(q^2)\) and the moving inverse-square pole disappears. Physical axial TT coframe strains still couple only to transverse gradients. In linearized GR two slowly comoving rest masses retain a nonzero Newton pole. The comparison can be made at arbitrarily small fixed nonzero speed. Recovering the frequency-independent scalar force on these histories requires \(|z|\epsilon^2/(J_c\ell)\to0\), which at fixed microscopic energies and axial group velocity requires \(\epsilon^2=o(|q|)\).

A real-space resolvent on all 343 intermediate states of the two-particle, one-flip seven-site periodic ring gave \(-0.370686349\) at rest and \(-1.428275514\) for a moving transfer, agreeing with the two time orders. The finite ring has a small uniform clock pin to isolate its blank, included in both calculations. The unpinned bulk formulas use the blank state obtained from increasing Dirichlet boxes, with the infrared pin removed at nonzero transfer. For unpinned \(q=10^{-4}\), the exact moving/static reduced response ratio was \(-1.12\times10^{-6}\) at fixed \(\epsilon=.77\) and approached one for \(\epsilon=q\). This comparison concerns the mixed perturbative coefficient and does not assume stable moving asymptotic particles at finite gain.

### A real emission channel at arbitrarily small speed

In three dimensions the same microscopic flip can be emitted by a single slow massive excitation, even in the homogeneous vacuum. Set \(a_0=\hbar=1\), \(b=J_c/\epsilon^2\), and choose small axial incident momentum \(p>0\). At \(\lambda=0\) the spectral coefficient of the first allowed emission is
\[
 \frac{\Gamma^{(2)}(p)}{\lambda^2}
 =\frac{2\pi}{\epsilon^2}\int\frac{d^3q}{(2\pi)^3}
   |\rho(p-q,p)|^2
   \delta(E(p)-E(p-q)-b\ell(q))
 =\frac{\mu^2|v|}{4\pi\epsilon^2(t+b)^2}[1+o(1)],\qquad
 v=2t\sin p,\quad p\downarrow0.
\]
To see that the support is genuine, fix the longitudinal emitted momentum \(z\). The transverse shell is the circle \((t+b)(u_x^2+u_y^2)=v\sin z-2(t\cos p+b)(1-\cos z)\), with \(u_i=2\sin(q_i/2)\). It exists for every \(0<z<2\arctan[t\sin p/(t\cos p+b)]\). The delta-function radial integral in \(u\) has factor \(1/[2(t+b)]\). The transverse change-of-variables Jacobian tends uniformly to one and the density tends uniformly to \(\mu\) over this shell. Integrating its azimuth and allowed longitudinal interval gives the coefficient above. The exact lattice shell integral divided by its leading value fell from 1.011667 at \(p=.12\) to 1.000182 at \(p=.015\). This is the weak-coupling, infinite-volume on-shell spectral weight. It implies an allowed perturbative energy-loss channel at arbitrarily small nonzero speed at fixed clock parameters. A claim about late-time decay at fixed gain would require further control. [Mobile exchange and emission checks](scripts/tensor_physical_source_exchange.py)
