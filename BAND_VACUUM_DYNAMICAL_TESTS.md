# What does the microscopic vacuum do when a gravitational wave drives it?

The two-orbital vacuum that generates the static curvature term has a measurable time response. Its absorption spectrum disagrees with the Lorentz continuation of its spatial response at finite probe mass. A second calculation identifies graviton interactions that even complete static measurements would miss. Both results concern specified models. The question of which microscopic dynamics yields general relativity remains open.

## Drive the occupied vacuum in real time

Set \(\hbar=1\) and take flat infinite space at unit lapse. Apply a spatially homogeneous shear \(q(t)=\mathrm{diag}(e^{s(t)},e^{-s(t)},1)\). A marked momentum mode has \(u=m^2+e^{-s}p_x^2+e^sp_y^2+p_z^2\). For regulator stiffness \(\Lambda>0\), mixing \(\epsilon>0\) and gain \(\eta>0\), the actual one-particle Hamiltonian and particle-hole energy are
\[
 h(u)=\begin{pmatrix}\Lambda u^2-\eta&\Lambda\epsilon u\\
                     \Lambda\epsilon u&\Lambda\epsilon^2\end{pmatrix},
 \qquad
 \Delta(u)=\sqrt{[\Lambda(u^2+\epsilon^2)-\eta]^2+4\eta\Lambda\epsilon^2}.
\]
The vacuum occupies the lower eigenstate at every momentum. A uniform perturbation preserves each momentum, so the transition to its upper orbital is the complete absorptive part of this band's linear shear response. A possible instantaneous elastic term has zero spectral discontinuity. Diagonalizing the displayed two-by-two matrix gives
\[
 V(u)^2=|\langle +|\partial_u h|-\rangle|^2
 =\Lambda^2\epsilon^2
 \frac{[\Lambda(u^2+\epsilon^2)+\eta]^2}{\Delta(u)^2}.
\]
For example this follows by writing \(h=h_0I+\boldsymbol d\cdot\boldsymbol\sigma\) and using \(|\boldsymbol d\times\partial_u\boldsymbol d|^2/|\boldsymbol d|^2\). The uniform shear contributes another factor \((p_x^2-p_y^2)^2\) to the squared matrix element.

Assume \(\Lambda(m^4+\epsilon^2)>\eta\), as in the stiff projection. Then \(\Delta\) is strictly increasing in \(u\ge m^2\). Per unit volume the positive-frequency spectral measure of \(\partial_s H\) is zero below \(\omega_0=\Delta(m^2)\); above it, with \(u=m^2+p^2\) and \(\omega=\Delta(u)\), its density is
\[
 \frac{d\nu}{d\omega}
 =\frac{p^5 V(u)^2}{15\pi^2\Delta'(u)} .
\]
The angular average of \((\hat p_x^2-\hat p_y^2)^2\) is \(4/15\). The radial delta function supplies \([2p\Delta'(u)]^{-1}\). Thus the absorption begins as a strictly positive constant times \((\omega-\omega_0)^{5/2}\). At large stiffness with all other parameters fixed the edge diverges as \(\Lambda(m^4+\epsilon^2)\). This is the first limit in the construction of the static curvature response.

By comparison, the proposed covariant continuation of that **projected static** inverse tensor kernel is \(K_2(x)=12m^2[1-L(x/(4m^2))]\), normalized to \(x\) in the infrared. For \(\omega>2m\),
\[
 \mathrm{Im}\,K_2(-\omega^2+i0)=\frac{6\pi m^2}{\omega/(2m)} .
\]
It turns on at a finite frequency with a nonzero right limit. Overall source and Fourier normalizations cannot change either edge law. Matching the threshold by rescaling the microscopic time would still leave the different exponent for the nondegenerate band. This comparison directly tests the *inverse metric response*, supplied by the effective action for an external shear. The separate spectral density of the exchanged metric, proportional to the imaginary part of its inverse, is a different measurement. At finite stiffness the spatial kernel also has regulator corrections. In the ordered stiff limit the finite-frequency mismatch is already decisive. Other dynamical registers could supply the missing response; attributing it to this occupied band alone fails the test. In the additional limit \(m\to\infty\) the proposed massive threshold also escapes fixed observational frequencies.

The numerical check diagonalizes an independently driven orbital and evolves its time-dependent Schrödinger equation for four oscillations. The measured resonant probability divided by the weak-drive prediction was \(0.999999980\). Independent frequency and momentum integrals agree, and the edge fit gives exponent \(2.49972\). [Executable shear experiment](scripts/tensor_band_real_time_shear.py) · [Static spatial measurements and covariant kernel](COVARIANT_BAND_CLOCK_SPECTRUM.md)

## The part of the Einstein kinetic term the vacuum can generate

At frequencies well below the particle-hole gap, the same experiment gives an affirmative result for the two tensor polarizations. The positive coefficient \(\mathcal I_s\) of \(\dot s^2/2\) is measured by a convergent spectral moment,
\[
 \mathcal I_s=2\int\frac{d\nu(\omega)}{\omega^3}
  =\frac{4}{15\pi^2}\int_0^\infty
      \frac{p^6 V(m^2+p^2)^2}{\Delta(m^2+p^2)^3}\,dp .
\]
This follows by subtracting the zero-frequency Euclidean response from the frequency-dependent two-level response before expanding. Each excitation contributes \(2|V_s|^2\omega_E^2/[\Delta(\Delta^2+\omega_E^2)]\), with \(V_s=(p_y^2-p_x^2)V\). In the stiff, weak-mixing regime at fixed \(m\) the leading result is
\[
 \mathcal I_s\sim\frac{\epsilon^2}{640\pi\Lambda m^5},\qquad
 a_{\text{one band}}\sim\frac{\eta\epsilon^2}{96\pi m^3}.
\]
The temporal coefficient uses \(\int_0^\infty t^6(1+t^2)^{-6}\,dt=3\pi/512\). The spatial coefficient is independently measured by varying the static geometry. Both limits follow by dominated convergence since \(u\ge m^2>0\). [Spatial coefficient from the occupied band](VOLUME_SCREEN_INDUCED_CURVATURE.md)

There is consequently an alternative, tuned scaling with \(\eta\Lambda=3/(20m^2)\) in clock units where the target speed is one. Sending \(\Lambda\) to infinity and \(\epsilon/m^2\) to zero gives \(\mathcal I_s/a_{\rm one\ band}\to1\). Taking a growing number of independent identical bands can hold the total spatial coefficient fixed as each contribution tends to zero. The finite mass \(m\) still controls spatial derivative corrections, so the agreement is at wavelengths much longer than \(m^{-1}\). In this scaling the low-frequency kinetic coefficient stays finite in the sum over copies, while the particle-hole thresholds move out of reach. No physical argument currently selects this number of species or this calibration.

There is a definite sign test left over after any normalization of this kind. At an arbitrary constant spatial metric, let \(H=q^{-1}\dot q\). The only dependence on its strain in the vertex is \(-p_i H_{ij}p_j\) in an orthonormal frame. Angular integration gives \([(\operatorname{tr}H)^2+2\operatorname{tr}(H^2)]/15\) times the radial fourth moment. Changing momentum variables supplies \(\sqrt{\det q}\). A positive uniform lapse \(N\) multiplies the vertex and the gap by \(N\), yielding an overall \(1/N\) in the spectral moment. Once the shear coefficient is calibrated to \(a\), the two homogeneous kinetic densities are
\[
 \mathcal L_{\rm band}=\frac{a\sqrt q}{8N}
   [2\operatorname{tr}(H^2)+(\operatorname{tr}H)^2],\qquad
 \mathcal L_{\rm Einstein}=\frac{a\sqrt q}{4N}
   [\operatorname{tr}(H^2)-(\operatorname{tr}H)^2].
\]
For \(q=e^{2\sigma}I\) relative to \(q=\mathrm{diag}(e^s,e^{-s},1)\), the conformal-to-shear inertia ratio is **\(+15\)** for the occupied band and **\(-12\)** for the Einstein metric at prescribed lapse. The deficit is precisely \(-3a\sqrt q(\partial_t\log\sqrt q)^2/(2N)\). Every independent copy has the same sign. The negative gravitational conformal direction is a constraint direction before one chooses physical time. Supplying its dynamics calls for a clock or gauge mechanism. Choosing a signed sector and imposing the Einstein constraint would assume part of the desired conclusion. The ratio here tests a specific pre-constraint kinetic reconstruction; it describes no negative-norm physical graviton. [Numerical inertia and angular-response tests](scripts/tensor_band_real_time_shear.py)

This calculation reproduces the entire positive part of the previously measured Gaussian-screen metric. The reference-spin construction can supply the deficit: set \(z^2=3\sqrt q\) in its signed kinetic term \(-2a\dot z^2/N\). The required coefficient follows immediately by differentiation. Combining them would replace the positive screen inertia with the fermionic spectral moment, counting it once. The spin reference used for the negative term is an excited coherent reference of the underlying cell. Preparing that reference and locking its amplitude are physical inputs. [Spin reference and its actual ground](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

The sign obstruction extends to any differentiable, gapped Hamiltonian coupled instantaneously to externally prescribed real metric coordinates \(q^A\) with no explicit source-velocity terms. In its nondegenerate ground, if the spectral moment converges, every real variation \(v\) has symmetric induced inertia
\[
 v^A\mathcal I_{AB}v^B=2\sum_{n>0}\frac{|\langle n|v^A\partial_A H|0\rangle|^2}{(E_n-E_0)^3}\ge0 .
\]
A second derivative of \(H\) contributes a frequency-independent contact term. An antisymmetric Berry response is first order in frequency. Neither supplies a negative symmetric inertia. This bound concerns variations in external coordinate time. Relational time, constraints and explicit microscopic couplings to metric velocities fall outside its hypotheses. It identifies what a vacuum derivation of the signed trace would have to change.

## Measuring the signed term with two true ground states

An interference experiment gives a concrete way to obtain the missing sign without an excited reference. Put one volume-sensitive two-level system in each coordinate cell of volume \(v_x\). With \(V=\sqrt q\), choose a gap \(\Delta_c>0\) and real ground vector \(|0(\theta)\rangle=(\cos\theta,\sin\theta)\), with Hamiltonian \(N\Delta_c[1-|0(\theta)\rangle\langle0(\theta)|]\). Its static ground energy vanishes for every \(V\). Drive the filled band in one Ramsey arm and the volume-sensitive ground in the other. Each inactive system can remain in its initial ground. Use identical initial and final Hamiltonians in both arms so that an externally controlled closed cycle gives an interference measurement.

In the rotating eigenbasis the off-diagonal angular velocity has magnitude \(|\dot\theta|\). Eliminating the excited level gives a ground energy shift \(-\dot\theta^2/(N\Delta_c)\) at second order in derivatives, and hence a positive phase \(+\int\dot\theta^2/(N\Delta_c)\,dt\) for the volume arm. Reading the band arm against that arm conjugates the latter phase. The calibration
\[
 \theta(V)=\theta_{\rm offset}+\sqrt{6a\Delta_c v_x V}
\]
gives exactly the missing phase density \(-3a V(\partial_t\log V)^2/(2N)\) after summing the cells. This works at every positive volume in the slow limit. The coefficient and volume coupling are choices of detector. For a closed sinusoidal excursion, direct two-level Schrödinger evolution gave a phase-to-prediction ratio of \(1.000257\) and visibility above \(0.999999999\) for the slowest pulse tested. The two ground-state experiments together reproduce the complete prescribed-lapse, homogeneous Einstein kinetic form in their *relative phase*. [Pulse and Ramsey checks](scripts/tensor_band_real_time_shear.py)

There is a direct test of whether this already makes the metric gravitate. For a branch-controlled Hamiltonian \(H_{\rm joint}=|A\rangle\langle A|H_A(q)+|B\rangle\langle B|H_B(q)\), the force on an autonomous common metric coordinate is \(-p_A\langle\partial_q H_A\rangle_A-p_B\langle\partial_q H_B\rangle_B\) in any state, with the branch probabilities \(p_A,p_B\). The off-diagonal Ramsey coherence is absent from this operator. The conjugate phase in the readout supplies no negative force on the common coordinate. A derivation of the Hamiltonian constraint would need a physical preparation and evolution law that enforces it for arbitrary local lapses. The Ramsey construction on its own therefore resolves the phase measurement and leaves that dynamical problem open.

A two-level detector coupled to volume **momentum** can instead exert the missing signed force on the physical metric. The sign of its unconstrained dispersion and the selection of the constrained wave state can be tested independently. [Local momentum coupling](LOCAL_VOLUME_MOMENTUM_CONSTRAINT.md) · [Compact wave in a stationary ground](HELICAL_AREA_CLOCK_GROUND.md)

## The first vacuum interaction in the covariant trace

Consider the particular nonlinear Euclidean interpolation \(-3\pi\gamma^2\operatorname{Tr}_4(m^2-\Delta_g)^{-5/2}/2\), with a volume subtraction and normalization \(-a\int R\,dV\). It reproduces the spatial band energy on every ultrastatic product. In the bulk derivative expansion, modulo the Euler term and total derivatives, the next terms are \(-a m^{-2}\int (3R^2/40+3R_{ab}R^{ab}/20)\,dV\). This follows from the scalar heat coefficient \((5R^2-2\mathrm{Ric}^2+2\mathrm{Riem}^2)/360\) and the four-dimensional Euler identity. In pure vacuum, without a cosmological term, these operators can be removed to first order by a local metric field redefinition proportional to the Ricci tensor and its trace. Hence the on-shell flat-space pure-graviton tree amplitudes agree with Einstein gravity through this order. A boundary or coupling to matter needs its own matching.

At six derivatives the agreement fails. Define \(I_1=R_{ab}{}^{cd}R_{cd}{}^{ef}R_{ef}{}^{ab}\) using positive curvature on a round sphere. On Ricci-flat four-manifolds the integrated scalar heat coefficient multiplying \(t^3\), with \((4\pi t)^{-2}\) extracted, is \(\int I_1\,dV/15120\) when divergence terms integrate to zero. An independent check uses Euclidean Schwarzschild, \(r_h=2M\), where the published local coefficient is \(9M^2/(7r^8)-194M^3/(63r^9)\). Its integral with volume \(32\pi^2 M r^2dr\) from \(2M\) to infinity is \(\pi^2/(1890M^2)\), equal to the integral of \(I_1/15120\). This is an integrated identity. A spatially varying source cannot be inserted after discarding a divergence. [Independent one-loop matching, Eq. (3.22)](https://arxiv.org/pdf/1611.02705#page=26) · [Local Schwarzschild coefficient, Eq. (18)](https://arxiv.org/pdf/1005.1427)

The ratio of the six-derivative Mellin moment to the Einstein normalization is \(6\Gamma(7/2)/\Gamma(3/2)=45/2\), apart from the factor \(m^{-4}\). Consequently the first on-shell bulk correction in this interpolation is
\[
 \boxed{\displaystyle -\frac{a}{672m^4}\int I_1\,dV.}
\]
The cubic Weyl contraction gives nonzero all-equal-helicity three-graviton amplitudes at complex on-shell momenta. Equivalently it changes physical scattering in higher multiplicity. Field redefinitions used for the curvature-squared terms leave its on-shell coefficient unchanged: their further induced terms contain Ricci curvature or its derivatives on Ricci-flat backgrounds. This is a low-energy tree-level Wilson coefficient of one proposed Euclidean extension. [Graviton amplitudes with cubic curvature interactions](https://doi.org/10.1103/PhysRevD.103.045015)

## Which observations could fix that interaction?

Even exact nonlinear knowledge of all unit-lapse spatial metrics leaves the cubic on-shell coefficient arbitrary. To see this, let \(\mathcal R\) be the Euclidean curvature operator on two-forms (one entry for each ordered choice \(a<b\)), and \(\star\) the Hodge operator. The local invariant
\[
  8\operatorname{tr}(\mathcal R^2\star\mathcal R\star)
\]
vanishes on every ultrastatic product: \(\mathcal R\) acts only on the spatial two-forms, and \(\star\) exchanges them with the time-space two-forms. Its first and second variations vanish at flat space on all perturbations. On a Ricci-flat Euclidean metric \(\mathcal R\) commutes with \(\star\), so the same invariant equals \(8\operatorname{tr}(\mathcal R^3)=I_1\). Adding a multiple to the action can therefore change or cancel the cubic vacuum vertex while preserving every ultrastatic measurement and every flat two-point check. At arbitrary inhomogeneous lapse its nonlinear static value need not vanish.

Even measuring **every static metric at arbitrary lapse** leaves an on-shell four-graviton ambiguity. Let \(P=R_{ab}{}^{cd}({}^\star R)_{cd}{}^{ab}\). A static metric admits time reversal. Its pseudoscalar \(P\) is time independent and odd under this isometry, so \(P=0\) pointwise. The parity-even term \(\int P^2\,dV\) vanishes on the entire static family, and starts at fourth order about flat space. A positive-energy massive pseudoscalar with a real Lorentzian coupling \(g_\chi\chi P\) gives a dynamical realization of this freedom at tree level. Comparing couplings zero and nonzero with the same spectator sector gives the same static result. The new exchange is proportional to \(g_\chi^2 P(M_\chi^2-\Box)^{-1}P\); its low-energy expansion starts with \(P^2\). This construction concerns an effective interaction below its cutoff. [Gravitational effective theory with quartic curvature operators](https://arxiv.org/abs/1704.01590)

There is an on-shell measurement that distinguishes these theories. Take two unit-frequency transverse waves along opposite \(z\) directions with plus and cross linear polarizations. In the conventions of the script, each individual linear curvature has \(P=0\), and their sum gives \(P=-16\) at unit Fourier amplitudes. In forward four-wave kinematics the coefficient multilinear in four individually labeled wave amplitudes in \(P^2\) is **1024**. Repeating with plus polarization for both beams gives zero for this operator. This number is a contact-vertex normalization on the specified waves. A microscopic scattering comparison must include the common Einstein diagrams, external-state normalization and any other independent interactions. A real-time response or equivalent information on nonstatic geometries is necessary to select this coefficient. [Exact curvature contractions and forward polarization test](scripts/tensor_band_vacuum_vertices.py)
