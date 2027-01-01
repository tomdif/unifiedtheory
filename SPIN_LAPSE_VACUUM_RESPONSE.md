# A common spin vacuum for the axial face lapse

On the axial periodic line, the transverse trace bending operator can mediate a physical hopping clock on the **same** local spin blocks. One virtual trace excitation is sufficient. For every anchor profile the initial trace state is empty, while the two physical polarizations can have arbitrary coherent amplitudes in a fixed low-occupation sector. This construction requires an explicit local coupling between trace and physical energy. Its coefficient and the choice of energy are microscopic inputs.

## The static and switched susceptibility of the qubit meter

Use \(n\ge3\) faces, \(Sx_j=x_{j+1}\), \(G=6I+S+S^t\), \(u=(I+S)x\), and set \(\hbar=1\). The face interpolation of the fine bending lattice is \(4G^{-1}u\). At capacity \(R=1\) the complete pinned scalar Hamiltonian used in [the finite-spin meter](scripts/tensor_packet_spin_lapse_meter.py) has, at zero source, a unique all-down state. Its one-excitation Hamiltonian relative to the ground is

\[
 M=2G+\delta I,\qquad \delta=\tfrac72(2n)^{-4}.
\]

Indeed both single-site \(Q^2\) and \(P^2\) are \(I/2\); \(N^3=N\). The full source linear in \(x\) is \(-9\sqrt{\ell}\sum_j u_j(b_j+b_j^\dagger)\) with \(\ell=1/5\). Ground-state perturbation for the readout \((b_i+b_i^\dagger)/(2\sqrt\ell)\) therefore gives \(9(M^{-1}u)_i\). A gain \(8/9\) gives the target to operator error \(O(n^{-4})\). The exact static defect was \(2.59\,10^{-5}\) at \(n=5\). The full 32-dimensional ground-state central difference agreed with the predicted *uncalibrated* derivative to \(1.18\,10^{-10}\).

With \(\Omega\) all down, the operator commutator obeys

\[
 [b_i(t),b_j^\dagger]\Omega=(e^{-itM})_{ij}\Omega .
\]

The commutator preserves excitation number, so the line also reduces its adjoint. A phase-sensitive probe at carrier \(\omega=\delta\) yields \(K=M-\omega I=2G\) exactly. It uses the complex lowering channel, or two quadratures, and the small calibrated detuning. A real static source uses the static susceptibility above. For the linear-response principle see [Kubo, J. Phys. Soc. Japan 12, 570 (1957)](https://doi.org/10.1143/JPSJ.12.570).

For a compact causal switch take \(g\) to be the distribution function of a sum of \(L\) independent \({\rm Uniform}[0,1]\) numbers and \(T=L\). The numbers simply specify a deterministic switch waveform. On the vacuum, integration by parts reduces \(i\int_0^Tg(T-s)e^{i\omega s}[b_i(s),b_j^\dagger]\,ds\) to the \(ij\) entry of

\[
 K^{-1}\{I-e^{-iKL/2}\operatorname{sinc}(K/2)^L\}.
\]

Since \(K\ge 8I\), the transient inverse error is at most \(4^{-L}/8\) in spectral norm. Real parts give Hermitian response operators on the same reducing line. This proves a response statement and requires external time and quadrature controls. The physical Hamiltonian construction below avoids implementing a commutator observable as a gate.

## Cancellation of spectator occupation in the shared block

In the symmetric active block of the [four-spin wave parent](SPIN_BLOCK_WAVE_PARENT.md), choose the orthonormal transverse trace flavor and retain the two physical shear flavors. With \(m_i\) total spectator occupation at site \(i\), the trace lowering has exact matrix element

\[
 b_i|t_i,m_i\rangle=\sqrt{t_i[1-(m_i+t_i-1)/R]}\,|t_i-1,m_i\rangle .
\]

This follows by counting vacuum-to-trace transitions in the permutation-symmetric basis. The local axial Hamiltonian at zero drive is \(H_B=2\sum_{ij}G_{ij}b_i^\dagger b_j\). Write \(P\) for its zero-trace sector on a space of fixed total physical occupation \(K_0<R\) and \(Q=I-P\). Since \(G\ge4I\), \(H_B\ge8\sum_i b_i^\dagger b_i\). At any occupied trace site, \(t[1-(m+t-1)/R]\) is concave for \(1\le t\le R-m\) and has the same value \(1-m/R\) at both endpoints. Thus

\[
 Q H_B Q\ge 8(1-K_0/R)Q .
\]

Write \(H_B^+\) for the inverse on \(Q\) extended by zero. At fixed spectator configuration let \(D_{ii}=\sqrt{1-m_i/R}\). Creating one trace quantum, propagating it, and removing it gives the exact operator identity

\[
 P b_i H_B^+ b_j^\dagger P
 =\big[D(2DGD)^{-1}D\big]_{ij}P
 =\big[(2G)^{-1}\big]_{ij}P.                                      \tag{1}
\]

All spectator configurations have the same scalar in (1), hence it holds on coherent superpositions, including both polarizations. Occupancy throughout the propagation changes the propagator and the two endpoint matrix elements with compensating factors. If some sites are saturated, the response is the inverse of the principal submatrix on unsaturated sites, extended by zero. For \(n=4\), saturating one site gives an inverse error \(0.0943627\) in operator norm.

## Why an odd contact is necessary for physical transfer

Let \(Z=(-1)^{N_{\rm trace}}\). The bending, the trace weak auxiliary, and any additional trace-even physical wave dynamics obey \(Z H[x](t) Z=H[-x](t)\) when the sole signed input is an anchor coupled linearly to the trace quadrature. Squared anchors give even constants. The propagators are therefore conjugate for *every* time-dependent anchor profile. Since \(ZP=P\),

\[
 P U[x] P=P U[-x] P .
\]

The same equality of observations holds for an initially trace-parity-invariant density matrix and any trace-even output. Consequently these interactions alone cannot produce a signed physical clock on the empty-trace preparation. With only trace terms, every individual spectator occupation is also conserved. The readout quadrature that gave the nonzero susceptibility is itself trace odd. To convert its sign into signed physical evolution one needs another trace-odd interaction, broken trace parity in the preparation, or a further signed control. This argument applies on the axial sector with the specified symmetry; unrestricted three-dimensional mixing requires a fresh symmetry test.

## An energy coupling that generates the clock in real time

Let \(E_i\) be a Hermitian local physical energy term conserving total spectator number and total trace number. Assume a uniform norm bound at fixed \(K_0,n\) as \(R\) increases. Symmetric-block hopping of either physical flavor between \(i\) and \(i+1\) satisfies these requirements. Define

\[
\begin{aligned}
 V_1&=-\sum_j u_j(b_j+b_j^\dagger),\\
 V_2&=4\sum_i(E_i b_i+b_i^\dagger E_i),\\
 H_\lambda&=H_B+\lambda V_1+\lambda^2 V_2 .
\end{aligned}                                                       \tag{2}
\]

The order in \(V_2\) matters when \(E_i\) moves physical occupation onto a site that already carries trace. Every term in (2) has bounded spatial support. The desired face coefficients occur nowhere in (2). Only the local neighbor sum \(u\) enters as a prescribed source. For \(t\) in a fixed compact interval, the common zero-trace preparation satisfies

\[
 \left\|e^{-itH_\lambda/\lambda^3}P-
 e^{\,it c/\lambda}\,e^{-itH_{\rm face}}P\right\|=O_{n,K_0,t}(\lambda),
 \quad c=u^t(2G)^{-1}u,\quad
 H_{\rm face}=\sum_i(4G^{-1}u)_i\, P E_i P .                       \tag{3}
\]

Here \(H_{\rm face}\) acts on \(P\). To obtain (3), block diagonalize the isolated low cluster of \(H_\lambda\) by the direct rotation from \(P\) to its low spectral projection. Both perturbations change trace number by one, so their first-order compressions vanish. In the effective low Hamiltonian, the coefficient of \(\lambda^2\) is \(-PV_1H_B^+V_1P=-cP\). Three appearances of \(V_1\) have odd trace parity and give zero at order three. The two mixed contributions at this order are

\[
 -P(V_2H_B^+V_1+V_1H_B^+V_2)P
   =8\sum_{ij}[(2G)^{-1}]_{ij}u_j\,PE_iP.
\]

In the first mixed term \(E_i\) acts on the outgoing zero-trace state, and in its adjoint it acts on the incoming state. This explains the particular local ordering in (2). The remaining generator error is \(O(\lambda^4)\); the direct rotation costs \(O(\lambda)\) on the initial and final preparations. Rescaling time gives (3). For multiple sequential lapse profiles with bounded total number of steps and bounded slow durations, the product error is bounded by the sum of the individual errors after accounting for their global phases.

The estimates at fixed graph are uniform in \(R\ge \max(1,2K_0)\). Put \(A=(H_B+I)^{-1/2}\). The form bound gives \(\|b_i A\|\le1/\sqrt8\). Hence \(\|AV_1A\|\) and \(\|AV_2A\|\) are uniformly bounded, using the specified norms of \(E_i\) and adjunction. On a fixed contour around zero inside the uniform gap, \((H_B+I)^{1/2}(z-H_B)^{-1}(H_B+I)^{1/2}\) is uniformly bounded by the spectral theorem. The corresponding Neumann expansion bounds the low projector and the compressed generator (contour integrals with weights \(1\) and \(z\)) analytically on an \(R\)-independent disk. The direct rotation has the same property, giving a uniform Taylor remainder in (3).

The axial \(R^{-2}\) weak terms in the pinned spin meter can also be retained. Their operator norm on the full register at zero input is bounded by \(C n/R\) from \(\|Q_i\|,\|P_i\|=O(\sqrt R)\) and \(N_i\le R\). Matching the primary drive amplitude in (2) requires original anchors \(x_{\rm pin}=\lambda x/(8\sqrt\ell)\), \(\ell=R/5\). The corresponding weak source and source-squared contributions obey the same bound at bounded \(\lambda,x\). At this choice the pure input scalar from the *centered* bending square in the finite-spin meter is exactly \(+\lambda^2c\), canceling the effective phase in (3) when retained. Dropping input scalars assumes a classically prescribed profile; coherent superpositions of profile controls require tracking their relative phases. Duhamel's bound adds \(O_{n,t}(1/(R\lambda^3))\) in (3). This allows \(R\lambda^3\to\infty\) at fixed graph while \(\lambda\to0\). It does not supply a simultaneous volume-uniform estimate or control other channels of the unconstrained multidimensional parent.

## Checks and physical scope

[The independent checker](scripts/tensor_spin_lapse_vacuum_response.py) uses exact finite Hamiltonian matrices, including the full trace ladder. Two independently shaped shared-block hopping clocks on four sites gave mixed commutator norm \(0.136667\) and defect \(3.33\,10^{-16}\) from (1). With both weak auxiliary and bending present, the directly evolved commutator on one spectator differed from bending alone by \(0.01099, 0.00535, 0.00174\) at \(R=3,6,12\), respectively, for time \(0.359\).

For the autonomous test at \(n=3,R=2,K_0=1\), the exact 54-state Hamiltonian included all admissible trace levels and physical bond hoppings with their hard-core square roots. Its trace gap was \(5.52786\). At slow time \(0.8\), successive halvings of \(\lambda\) from \(1/4\) to \(1/64\) gave projected evolution errors \(0.5896,0.2987,0.1498,0.0750,0.0375\) and final excitation leakage \(0.00271\). The only removed phase was the analytically calculated \(-\lambda^2c\). These tests cover finite axial dynamics. Deriving (2) from the original microscopic interactions, establishing the continuum constraint algebra on a common domain, and producing the three-dimensional gravitational energy remain open.

## Does the selected outgoing compact curvature supply the missing contact?

The [true lower spatial port](scripts/tensor_packet_radiative_clock.py) contains a trace-odd coupling to spatial shear stress. Its spatial dependence can be computed before identifying spin observables with coframe components. Set \(e_\perp=e^{\rho/2}\exp S\), \(e_{zz}=1\), \(S_{11}=-S_{22}=s,\;S_{12}=S_{21}=t\). Use a unit external lapse, the force-selected mean rotations, and periodic \(z\) with spacing \(a\). In this section the trace \(\rho\) is the physical log transverse area sampled at the coframe vertices. An additive constant related to normal ordering drops out of the commutator below.

For **constant** transverse area \(C=e^\rho\), the pointwise true shear Hessian (coefficient of squared shear amplitude) is exactly

\[
 C[(D^+s)^2+(D^+t)^2]+\eta_s(C)(\Delta s)^2+\eta_t(C)(\Delta t)^2,\qquad
 \eta_t(C)=a^5 C(1+C)/8,\qquad
 \eta_s(C)=\eta_t(C)+a^5(1-a^2)C^2/2 .
\]

The bond spring has the required derivative at flat area. The derivative of the higher-difference stiffness is \(a^5(11/8-a^2)\) and \(3a^5/8\), respectively, whereas multiplying the whole flat port by the trace would give \(a^5(3/4-a^2/2)\) and \(a^5/4\). These coefficients follow because the linear selected transverse rotations scale as \(\sqrt C\), and the projection of the return on the complementary rod supplies a second factor \(\sqrt C\).

### The complete mixed Taylor coefficient at nonuniform trace

Use the unscaled differences \(\delta f_j=f_j-f_{j-1}\), \(Lf_j=f_{j+1}-2f_j+f_{j-1}\), the shift \(Tf_j=f_{j+1}\), and \(\bar\rho=(\rho+T\rho)/2\). Write \(\langle\cdot\rangle\) for the average over the periodic sites. Let \(m=(3-2a^2)/8,\;d=(5-4a^2)/8\). The coefficient of first order in \(\rho\) and second order in shear of the outgoing mean energy is \(\mathcal C_s+\mathcal C_t\), with

\[
\begin{aligned}
\mathcal C_s={}&\left\langle
 \bar\rho(D^+s)^2
 -\left(\frac{11}{8a^2}+3a^6m\right)(L\rho)(Ls)^2\right.\\
 &\left.{}+a m\{(L\rho)L(s^2)+2(Ls)L(\rho s)\}
 +a d\{\rho(Ls)^2-2s(L\rho)(Ls)\}\right\rangle ,\\
\mathcal C_t={}&\left\langle
 \bar\rho(D^+t)^2+
 \frac{(\delta\rho)(T\delta t)^2-(T\delta\rho)(\delta t)^2}{8a^2}
 -\left(\frac1{4a^2}+\frac{a^6}8\right)(L\rho)(Lt)^2\right.\\
 &\left.{}+a\left\{\left(\frac18+\frac{1-a^2}4\right)(L\rho)L(t^2)
 +\frac14(Lt)L(\rho t)+\frac18\rho(Lt)^2
 -\frac{1-a^2}2t(L\rho)(Lt)\right\}\right\rangle .
\end{aligned}
\]

For the diagonal polarization put \(A=e^{\rho/2+s}, B=e^{\rho/2-s}\). The two selected rotations have perpendicular axes and scalar controls \(\delta A,-\delta B\). The \(xy\) ring and the linear returns of the transverse rings sum to \(-\langle(\delta A)(\delta B)\rangle/a^2\) through third order, yielding the endpoint-averaged spring. The transverse ring on a complementary rod of length \(g\) has angle \(\theta=LA\) or \(LB\). Its signed read times \(a^2\) includes

\[
 e^{-(1+g^2)(1-\cos(\theta/2))}\sin(2g\sin(\theta/2)),
 \qquad F_1(\theta)=\theta-11\theta^3/24+O(\theta^5).
\]

Summing its cubic on the two rings gives \(-11(L\rho)(Ls)^2/(8a^2)\). Up to total field degree three, the remaining true-level mixing on each ring is
\(a\,c(g)\theta^2-a^6 c(1)\theta_1^3\), with \(c(g)=[1+(5-4a^2)g^2]/16\) and \(\theta_1\) the linearized angle. This gives the remaining terms in \(\mathcal C_s\).

For the cross polarization use \(A=e^{\rho/2}\cosh t,\ B=e^{\rho/2}\sinh t\), the diagonal and off-diagonal transverse coframe entries. The transverse rotation vectors are \((-\delta B,\delta A)\) and \((-\delta A,\delta B)\). To third degree the horizontal component of twice the quaternion vector of \(q(v)q(w)^*\) is

\[
 v-w-v(|v|^2/24+|w|^2/8)+w(|w|^2/24+|v|^2/8).
\]

The cubic horizontal terms give the oriented difference in \(\mathcal C_t\) after periodic summation. Quaternion attenuation gives \(-(L\rho)(Lt)^2/(4a^2)\). At this order true-level mixing on the two rings gives the displayed \(a,a^6\) terms by expanding
\(a(1+|e|^2)((LA)^2+(LB)^2)/8+a(1-a^2)(A LA-B LB)^2/2\) and the lower-level gap. Transverse reflection changes the sign of \(t\) and preserves the summed energy; hence no \(\rho st\) term occurs. Direct differences of the original nine-coordinate solve, compact quaternion returns, and lower levels confirmed the complete coefficient on mixed random profiles at 9, 17 and 27 sites within \(1.3\,10^{-7}\).

### The distinction on a free wave and its quantum vacuum

For a smooth shear and trace the lattice Taylor terms have a controlled derivative expansion. For example the diagonal compact term is \(-11a^4\langle\rho''(s'')^2\rangle/8+O(a^6)\). Putting \(s\) on a freely propagating wave leaves this term generically nonzero. It vanishes on each fixed smooth wave in the refinement limit. A vacuum contains modes throughout the retained Brillouin zone, where the same finite difference can act with order-one strength.

Use the [free dispersions and canonical normalization](scripts/tensor_packet_radiative_clock.py) of each flat polarization, \(\phi=\sqrt2 s\) or \(\sqrt2 t\), and \(\hbar=1\). For a fixed nonzero trace momentum \(r\) take \(\rho_j=\exp(ira j)\). Compare the polarized coefficient above with the spring clock with the spin-face weights \(B=2\cos(ar/2)/(1+\cos^2(ar/2))\) and \(C_{\rm site}=B\cos(ar/2)\). Use the same prescribed kinetic lapse for both. In the matrix element between lattice momenta \(l\) and \(k=l+r\pmod n\), write \(h=\sin(ak/2)\). In the ultraviolet scaling \(ak\to\theta\), the limits of the difference of spring matrices are

\[
 d_s(\theta)=r^2(22h^4-h^2/2),\qquad
 d_t(\theta)=r^2(4h^4+h^2/2),\qquad h=\sin(\theta/2).
\]

Indeed \(L\rho=-4\sin^2(ar/2)\rho\) and \(L\) on a fast mode tends to \(-4h^2\). The endpoint spring supplies \(-r^2h^2/2\); the oriented cross term contributes \(+r^2 h^2\). All true-level mixing contributions are \(O(a)\) in the high-mode symbol uniformly for fixed \(r\). For the flat quadratic Hamiltonian \(H_0\), the norm squared of \([H_0,\delta H_r]\Omega\) is \(\sum_{k,l}(\omega_k+\omega_l)^2|\delta K_{kl}|^2/(8\omega_k\omega_l)\), using the one allowed transfer per \(k\) and omitting zero modes. The frequency ratio tends to 4 off the isolated nodal angle and stays bounded for fixed integer \(r\) on nonzero modes. The normalized norm follows by Riemann summation:

\[
 \lim_{n\to\infty}\frac{\|[H_0,\delta H_r]\Omega\|}{\sqrt n}
 =\begin{cases}
 |r|^2\sqrt{2009/32}&\text{plus},\\
 |r|^2\sqrt{183}/8&\text{cross}.
 \end{cases}
\]

This comparison supplies an obstruction to replacing the prescribed spatial coupling with this raw curvature port. The conditional pin, quantum rotation fluctuations, other cubic interactions, and a microscopic identification of \(\rho\) with the spin-trace quadrature are additional dynamical questions.

**Arbitrary scalar retiming of the trace.** A translation-covariant linear identification of the trace with a single external profile multiplies its \(r\)-th Fourier component by a number \(g_{n,r}\). A complex gain also includes a spatial phase shift. The raw and target symbols in this comparison are real, so an imaginary gain cannot reduce the least-squares error. For a bounded normalized error the gain must be \(1+O(a^2)\), since the leading spring is \(4h^2/a^2\) on a positive measure of modes. Writing \(g=1+c\,a^2r^2/4\) adds \(cr^2h^2\) to the two limiting symbols. Exact finite-dimensional least squares is a one-dimensional orthogonal projection, and its normalized numerator and denominator converge by the same Riemann sums. For the plus polarization the optimal total \(h^2\) coefficient is \(-55/3\), giving \(c=-107/6\). For one shared profile on both polarizations the optimum is \(c=-65/6\). With \(\langle h^4,h^6,h^8\rangle=(3/8,5/16,35/128)\), the limiting optimal defects divided by \(\sqrt n\) are respectively

\[
 |r|^2\sqrt{605/192}\quad\text{and}\quad |r|^2\sqrt{4153/192}.
\]

At \(n=65537,\ r=1\) the full-symbol finite sums gave \(1.775195\) and \(4.651040\), respectively. A modification of the shear or kinetic vertex could affect these conclusions. Scalar face placement or a redefinition of the soft trace by itself cannot remove the high-frequency return. [Reproducible tests](scripts/tensor_spin_lapse_curvature_vertex.py)

For a modified compact detector with normalized diagonal response \(F_1(\theta)=\theta-d_3\theta^3+O(\theta^5)\), the same two plus rings give \(-3d_3(L\rho)(Ls)^2/a^2\), replacing \(22h^4\) in the scaled ultraviolet symbol by \(48d_3h^4\). Here the derivation keeps the complementary-rod linear law \(F_g'(0)=g\) near flat rods, the \(xy\) ring, and the uniformly \(O(a)\) level-mixing bound. A normalized signed Gaussian profile

\[
 F_1(\theta)=e^{-\delta(1-\cos(\theta/2))}
       \frac{\sin(2\alpha\sin(\theta/2))}{\alpha},
 \qquad \delta\ge0,
\]

has \(d_3=1/24+\delta/8+\alpha^2/6\ge1/24\), with the continuous limit at \(\alpha=0\). Positive normalized mixtures obey the same inequality when the cubic Taylor moments exist and the remainder estimates apply through refinement. Even after optimal scalar retiming their plus-polarization defect per \(\sqrt n\) is bounded below asymptotically by \(48d_3 |r|^2\sqrt{5/768}\ge |r|^2\sqrt{5/192}\). Changing the port's linear coupling to the rod, allowing cutoff-dependent nonuniform corrections, or combining signed outputs requires a separate test.

### An actively rotated signed measurement

If a second *physical measurement* exchanges \(s,t\) by an active \(45^\circ\) transverse rotation, averaging the two screens makes the quadratic response identical for both polarizations. For the Gaussian compact read \(\exp[-\delta(1-W_0)]\sin(2\alpha\,e\cdot W_{\rm vec})/\alpha\) at the flat rod, the cross coefficient of \(h^4\) is \(2\delta\). Indeed the flat rod projects the linear cross holonomy on \(L\rho/2\), so that the sine cubic itself has no \(\rho t^2\) part; attenuation supplies \(-\delta(L\rho)(Lt)^2/(8a^2)\). The averaged \(h^4\) coefficient is \(A=1+4\delta+4\alpha^2\). For the actual read with scalar tag \(b>0\), divided by \(b\), one has \(\delta=1+b^2,\;\alpha=b\). Tags 1 and 2 therefore give \(A=13,37\). Combining the two screen-averaged reads with respective weights \(37/24,-13/24\) preserves the linear spring and cancels the entire \(a^{-2}(L\rho)(LS)^2\) term at cubic order.

The remaining geometric spring and oriented difference have the exact bond multiplier, with \(c=\cos(ar/2)\),

\[
 c+\tfrac12c(1-c^2)=\frac{3c-c^3}{2},\qquad
 \frac{3c-c^3}{2}-\frac{2c}{1+c^2}
 =-\frac{c(1-c^2)^2}{2(1+c^2)}.
\]

This is the four-site Lagrange midpoint rule. At fixed \(r\) the error is \(O(a^4)\) before applying the two spatial differences, hence \(O(a^2)\) in the high-mode spring. Uniformly bounded level-mixing cubic stencils give \(O(a)\) in that spring. Consequently the fixed-\(r\) commutator defect relative to the spin-face **spatial** clock is \(O(a\sqrt n)=O(\sqrt a)\) on the specified free vacuum. The mixed-Taylor extractor evaluated both Gaussian gains and both actively rotated strain profiles directly from their true compact returns. On random mixed profiles the combined cubic agreed with its analytic coefficients to \(1.03\,10^{-7}\).

The two oriented responses require physical control. Relabeling a transverse basis rotates both the apparatus and its input and leaves its signal unchanged. One alternative to physically tilted detector routes would be a verified active spin-two operation rotating the *strain alone* while keeping the tagged apparatus fixed, followed by the inverse rotation. In the signed diagonal response the negative weight can alternatively be obtained using the opposite scalar tag with positive hardware weight and division by \(|b|\). Its true-level mixing has a different \(O(a)\) contribution. This construction controls the specified cubic comparison at the selected mean. It does not derive a unique readout from the undriven vacuum, its kinetic lapse, or the full constrained Hamiltonian.

## Can the native tagged packet select the signed moments?

At fixed flat rods the actively orientation-averaged *raw* compact read with scalar time-rod gain \(b\) has linear slope \(b\) and unwanted high-frequency coefficient \(5b+8b^3\). A positive distribution of raw gains with a nonzero mean would cancel the compressed cubic coefficient if
\[
 \langle b^3\rangle/\langle b\rangle=-5/8 .
\]
This condition concerns the signed raw readings; dividing each reading by its own gain changes the measure that enters it.

**The actual microscopic tag.** The original packet has an inert sector and an active Gaussian sector. Its Bernoulli tag of occupation \(w=a^2\) takes values 0 and 1. The number \(b=N\) is the coefficient of the supplied time rod \(N I_2\), up to the fixed plaquette orientation. At identity holonomy its entire Hamiltonian is \(a^{-4}(I-|\Omega_N\rangle\langle\Omega_N|)\), with \(\Omega_N=\sqrt{1-w}\,|0\rangle\oplus\sqrt w\, f_N\). The active real Gaussian is centered at \(Nq\), \(q=\operatorname{vec}_{\mathbb R}I_2,\ \|q\|^2=2\). Its Born covariance is \(I/2\). Thus the directly observed unbiased time coordinate \(X=q\cdot Q/2\), conditional on an active tag, has mean \(N\), variance \(1/4\) and \(\langle X^3\rangle/\langle X\rangle=N^2+3/4\) when \(N\ne0\). Averaging \(m\) active observations gives \(N^2+3/(4m)\). Assigning zero to the inert branch multiplies both odd moments by \(w\). The original compact packet overlap has already integrated the active Gaussian fluctuations. Substituting a random draw of \(X\) for its control \(N\) would specify a further operation. [Exact lapse pin](LORENTZ_PACKET_LAPSE_PROJECTION.md) · [Original eight-coordinate overlap](scripts/tensor_lorentz_packet_transport.py)

The pinned rays have \(\langle\Omega_b|\Omega_c\rangle=1-w+w\exp[-(b-c)^2/2]>0\). A self-adjoint tag cannot assign distinct *sharp* gains to these rays. A direct integral with orthogonal gain labels would allow such control, but at identity holonomy every fiber has exactly zero ground energy. Its flat pin supplies no preferred distribution. A future-oriented time rod has \(N>0\); for any positive distribution on gains of a single sign the ratio of the moments is positive. Exact sign symmetry instead annihilates both odd moments.

**A joint test using the signed volume of the observed rods.** The original spatial-coordinate readouts give the independent noisy rod columns \(A=E+ZD\) conditional on positive tag counts per rod. Here \(E\) is the true frame, \(Z\) has independent standard real Gaussian entries, and \(D=\operatorname{diag}(1/(2\sqrt{m_i}))\). In densitized unit lapse the time rod has proper length proportional to volume, so the signed volume of this *same measured frame* gives a candidate with both signs in its support. [Measured-frame preparation](PACKET_RELATIONAL_FRAME.md)

For equal widths \(D=\sigma I\), the exact moments are
\[
 \mathbb E\det A=\det E,\qquad
 \frac{\mathbb E(\det A)^3}{\det E}
     =(\det E)^2+3\sigma^2\|\operatorname{cof}E\|_F^2+
          12\sigma^4\|E\|_F^2+60\sigma^6 .
\]
Use a signed singular-value decomposition of \(E\), expand three determinants, and average the three entries in each row. The Gaussian third moment is the product of the three means plus the three covariance-times-mean terms. Summing the \(6^3\) terms gives the displayed polynomial. For unequal positive widths write \(A=(E D^{-1}+Z)D\); the ratio stays strictly positive. Further averaging over observed tag counts keeps its sign since \(\mathbb E[\det A\mid D]=\det E\).

In fact **the orientation remains biased toward the true orientation conditional on the entire measured Gram matrix**. Suppose \(E\) is nonsingular and fix any full-rank \(G=A^tA\). In \(A=O\sqrt G\), the conditional orientation has Haar density proportional to \(\exp(\operatorname{tr}(O^t C))\) on \(O(3)\), with \(C=ED^{-2}\sqrt G\). A singular-value decomposition reduces to \(\Sigma>0\); it multiplies the conditional orientation sign by \(\operatorname{sgn}\det E\). To show positivity for \(\Sigma\), expand its exponential under the Haar integral with insertion \(\det O\). The coefficient before the \(1/k!\) factor is
\[
 \operatorname{tr}\left(\Sigma^{\otimes k}P_k\right),\qquad
 P_k=\int_{O(3)}(\det O)\,O^{\otimes k}\,dO .
\]
\(P_k\) is the orthogonal projector onto tensors transforming by the determinant character, so every coefficient is nonnegative. The completely antisymmetric tensor at \(k=3\) supplies the strictly positive coefficient \(\det\Sigma\). Compactness justifies termwise integration. Thus for *every* orientation-blind positive conditioning and gain magnitude \(g(G)\ge0\), the variable \(B=\operatorname{sgn}(\det A)g(G)\) has all nonzero finite odd moments of the same sign. Correlating the gain with both measured volume and measured shape in this way cannot produce the required opposite signs. The statement applies to a gain chosen from these data at fixed detector law. If the data themselves modify the conditional shear or holonomy vertex, the joint response must be derived again.

**Promoting the time rod to a quantum coordinate.** In the flat protected-pin kinetic construction, the reduced Berry connection along \(b\) vanishes because the fixed active momentum is orthogonal to \(q\). The Born–Huang term of an unprotected kinetic compression is a constant because \(\|\partial_b\Omega_b\|^2=w\). Neither fixes an origin or skewness for \(b\). A natural additional class of real positive one-coordinate dynamics still excludes the required law. Take \(H=-D_0\partial_b^2+V(b)-Jb\) on the whole real line, \(D_0>0\), with \(V\) even and confining, a positive differentiable ground \(\psi\), and decay ensuring the Wronskian below tends to zero. At \(J>0\) put \(f(x)=\psi(x)\), \(g(x)=\psi(-x)\) for \(x>0\). The eigenvalue equation gives
\[
 (f'g-fg')'=-(2J/D_0)x f g .
\]
The Wronskian is positive and \(f/g\) increases from 1. Therefore every finite odd moment is positive. Reflection gives the opposite signs for \(J<0\); \(J=0\) gives zero slope. This includes anharmonic and double-well symmetric clock potentials. An orientation–magnitude correlation reversing the sign preference on part of the support requires further symmetry-breaking dynamics or a directed gain selection.

**What a two-rate law accomplishes.** Gains \(1,-2\) with probabilities \(74/87,13/87\) give \(\langle B\rangle=16/29\), \(\langle B^3\rangle/\langle B\rangle=-5/8\). These weights are compatible with a positive classical mixture or an externally fixed orthogonal control. For physical rescaling \(B\mapsto NB\) of a fixed time-rod preparation the normalized unwanted coefficient becomes
\[
 5+8N^2\frac{\langle B^3\rangle}{\langle B\rangle}=5(1-N^2).
\]
Consequently the flat-spacing cancellation at normalized lapse 1 does not extend to an open interval of time-rod lengths under the same scaling. Using an independent signed tag and an externally weighted unit-lapse port changes this hypothesis.

There is a further distinction for an unprotected coherent control \(\chi\). With \(U(B)=5B+8B^3\) and a finite sixth moment, even a tuned state with \(\langle U(B)\rangle=0\) obeys
\[
 \frac{\|(I-|\chi\rangle\langle\chi|)U(B)\chi\|}
 {|\langle B\rangle|}\ge5 ,
\]
since \(U(B)^2\ge25 B^2\). The two-rate example gives \(56.2167\). Full outgoing amplitudes into different orthogonal tag sectors add in squared norm. The scalar cancellation is accessible after projecting onto the prepared line, protecting it dynamically, or forming an actual signed sum of simultaneous port Hamiltonians. It cannot be inferred for a lone unprotected diagonal gain. For a single global label uncorrelated with the incoming free wave, even a gain-dependent scalar retiming can only alter the \(h^2\) kernel at the relevant order. The component of \(h^4\) orthogonal to \(h^2\) is controlled by \(\langle h^8\rangle-\langle h^6\rangle^2/\langle h^4\rangle=5/384\), yielding a residual at least \(5|r|^2\sqrt{5/768}\) per shear per \(\sqrt n\) after normalizing by the mean slope. This bound concerns resolvable tag branches. [Exact-moment and pin checks](scripts/tensor_packet_signed_tag_moments.py)
