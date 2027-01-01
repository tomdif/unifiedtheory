# What a microscopic vacuum can contribute to the clock

A local register supplies one measured coefficient of the Einstein sector with two transverse symmetries. Requiring the same register to propagate that shape at a finite limiting speed places an additional restriction on its ground state. An entangled spin chain supplies an exact test of both the speed and the quantum energy-current algebra.

## Shear stiffness from the probability of an occupied screen

On one cell take two orthogonal sectors, an empty flag and a shape-carrying spin register. In the second let \(v_M\) be the normalized real squeezed-screen vacuum with unimodular precision \(M\). Finite-spin versions and their Gaussian limit are given by the two-mode collective-spin construction. Use the following family with an independently measurable projector expectation \(A\) in \((0,1)\):
\[
 |u(A,M)\rangle=\sqrt{1-A}|0\rangle+\sqrt A\,|1,v_M\rangle .
\]
All uniform product preparations are exact zero-energy ground states of the fixed positive Hamiltonian \(J\sum_x(I-\mathrm{SWAP}_{x,x+1})\) on complete neighboring cells. For different neighboring preparations the link energy divided by \(J\) is exactly
\[
 1-\left|\sqrt{(1-A)(1-B)}+\sqrt{AB}\,\langle v_M|v_{M'}\rangle\right|^2 .
\]
The Gaussian overlap squared is \(4/\det(M+M')\). Expanding the exact link to quadratic order gives the line element
\[
 \frac{dA^2}{4A(1-A)}
 +\frac A8\operatorname{tr}\big[(M^{-1}dM)^2\big].
\]
Thus a fixed exchange makes the shear stiffness linear in the measured occupation with both polarizations, including noncommuting shape variations. An overall calibration sets the units. Interpreting this occupation as transverse area is an input, the area interval is bounded, and the extra area stiffness is positive. The construction supplies a spatial stiffness measurement. For a single tangent excitation its exact wave energy is \(2J(1-\cos k)\). [Finite-spin screen and overlap construction](scripts/tensor_squeezed_plane.py) · [Finite-capacity occupied exchange checks](scripts/tensor_occupied_shape_vacuum.py) · [Required nonlinear clock coefficients](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)

## A spectral obstruction for uniform product vacua

Let a translation-invariant finite-range Hamiltonian with uniformly bounded interactions have a differentiable family of exact product ground states \(u(s)^{\otimes L}\) on periodic rings. On a fixed member choose the phase so its nonzero tangent is orthogonal, and normalize it at one site. Write \(|x\rangle\) for changing only site \(x\) to this tangent. The states \(|x\rangle\) are orthonormal. Differentiating the ground-state eigenvalue equation gives \((H-E_0)\sum_x|x\rangle=0\). Set \(|k\rangle=L^{-1/2}\sum_x e^{ikx}|x\rangle\).

The matrix elements \(t_d=\langle0_{\rm site}|(H-E_0)|d\rangle\), with the bra a one-site tangent at the origin, vanish for distinct sites beyond the interaction range. Each nonzero off-diagonal entry is bounded by the sum of local interaction norms meeting both sites. Translation invariance gives \(E(k)=\langle k|(H-E_0)|k\rangle=\sum_d t_d e^{ikd}\). Positivity, \(E(0)=0\) and \(2|1-\cos(kd)|\le k^2 d^2\) imply
\[
 0\le E(k)\le E(k)+E(-k)\le Ck^2,\qquad C=\sum_{d\ne0}d^2|t_d|.
\]
The bound is uniform in volume. It allows interactions that couple a one-site tangent to many excitations and requires no assumption of frustration freeness. By the spectral theorem, at most \(C|k|/c\) of this normalized tangent's spectral weight can lie at energies at least \(c|k|\), for any fixed \(c>0\). A purported relativistic graviton carrying a nonvanishing fraction of this shape readout fails this test. The script also tests a positive three-site interaction that mixes the tangent with additional eigenstates. [Finite spin example with nonzero spectral variance](scripts/tensor_occupied_shape_vacuum.py)

For a correlated ground \(\Omega\) and a bounded local Hermitian readout \(O_x\), put \(O_k=L^{-1/2}\sum_x e^{ikx}(O_x-\langle O_x\rangle)\), \(S(k)=\|O_k\Omega\|^2\) and \(F(k)=\langle O_k\Omega,(H-E_0)O_k\Omega\rangle\). Suppose the zero mode has zero energy moment. The double commutator \(F(k)+F(-k)=\langle[O_{-k},[H,O_k]]\rangle\) is an even trigonometric polynomial of uniformly bounded degree and coefficients by locality. Its zero at \(k=0\) gives \(F(k)\le Ck^2\). If a fraction \(\eta>0\) of the spectral weight lies above \(c|k|\), then \(S(k)\le C|k|/(\eta c)\). This is a measurable necessary condition. An entangled ground can realize it explicitly.

## Linear propagation and the mixed commutator from an entangled spin vacuum

Use the nearest-neighbor spin-\(1/2\) XX exchange with hopping \(t>0\) and lattice spacing one. Take a periodic ring of \(L=4m+2\) sites in the half-filled ground. The Jordan–Wigner transform gives periodic free fermions in this odd-particle-number sector, with dispersion \(-2t\cos p\) and all \(|p|<\pi/2\) occupied. For \(k=2\pi n/L\), \(0<n<L/2\), the occupation-density mode creates exactly \(n\) orthogonal particle–hole states of equal squared amplitude \(1/L\). Hence \(S(k)=|k|/(2\pi)\). Every energy in their spectral support is between \(v_F\sin k\) and \(2v_F\sin(k/2)\), with \(v_F=2t\). All approach \(v_F|k|\) with relative error \(O(k^2)\). This is a linear signal derived from the ground-state filling and the bond Hamiltonian.

Use the actual bond energy \(h_x\) and its measured continuity current \(j_x=i[h_{x-1},h_x]\). Define \(h_k=L^{-1/2}\sum_xe^{ik(x+1/2)}h_x\) and \(j_k=L^{-1/2}\sum_x e^{ikx}j_x\). The exact continuity identity is \([H,h_k]=2\sin(k/2)j_k\). The \(n\) positive-momentum particle–hole states have midpoint offsets \(s_l=(2\pi/L)(l-(n+1)/2)\) from the right Fermi point, \(1\le l\le n\). Their energy weights are \(v_F^2\sin^2(s_l)/L\) and their excitation energies are \(2v_F\sin(k/2)\cos s_l\). Negative momentum gives the left Fermi point and reverses the current.

In circle units set \(B_L=L^{3/2}/(2\pi v_F)\), \(\mathcal H_n=B_L h_{-k}\), \(\mathcal D_n=B_L j_{-k}/v_F\). At fixed positive integer \(n\),
\[
 \lim_{L\to\infty}\|\mathcal H_{-n}\Omega\|^2=\frac{n^3-n}{12},
 \qquad
 \lim_{L\to\infty}\langle[\mathcal D_n,\mathcal H_{-n}]\rangle
 =\frac{n^3-n}{6}.
\]
Both follow from \(\sum_l(l-(n+1)/2)^2=(n^3-n)/12\). The second uses both Fermi points and the current continuity identity. This independently reproduces the one-positive-channel central contribution of the flat oscillator calculation from a local spin Hamiltonian and its entangled vacuum. The checks include the exact 252-dimensional half-filled spin Hamiltonian on ten sites and the analytic finite-volume sum through 20,002 sites. At \(n=3\) the latter gives 3.999999671. These are vacuum matrix elements. Establishing the full operator algebra on the low-energy states of a gravitational lattice would require further tests. Lattice stress tensors for critical spin chains have a substantial prior literature. [Microscopic spin and finite-size verification](scripts/tensor_entangled_vacuum_current.py) · [Koo and Saleur](https://arxiv.org/abs/hep-th/9312156)

An exact sign test applies more generally. Define \(F_h(k)=\langle h_k\Omega,(H-E_0)h_k\Omega\rangle\) in any ground satisfying the same continuity convention. For \(0<k<\pi\),
\[
 \langle[j_{-k},h_k]\rangle
 =\frac{F_h(k)+F_h(-k)}{2\sin(k/2)}\ge0.
\]
It vanishes precisely when both energy modes have support only in the ground space. Independent positive-energy sectors with additive physical currents therefore add nonnegative contributions. For the XX chain a vacuum-energy shift linear in mode number cannot remove the cubic term. An interacting or relational gravitational constraint could have a signed contribution relative to the physical clock. Its realization and the survival of the two tensor polarizations in the same vacuum are open.

## Does adding a reversed copy supply the missing sign?

In two identical XX chains with positive physical Hamiltonian \(H_L+H_R\) the difference of bond energies \(C_x=h_{x,L}-h_{x,R}^{T}\) and the sum of the two measured currents have zero mixed vacuum commutator expectation in the doubled ground, by exchange symmetry. Also, for the maximally entangled state of a band and its conjugate, every difference \(C_x\) vanishes if the band is invariant under the bonds. The half-filled band is one example. There is an exact price for imposing all these local differences on *one* state.

Let \(t>0\) be the hopping and define \(V_y=\exp(i\pi C_y/t)\). On either chain \(\exp(i\pi h_y/t)=Z_yZ_{y+1}\), from the two-site spectrum \(0,\pm t\). For \(x=y+1\), \(V_y\) reverses the sign of \(h_{x,L}\). Thus \(C_y\Psi=0\) forces \(\langle h_{x,L}\rangle=0\). More generally the spectrum of \(C_y/t\) belongs to \(\{0,\pm1,\pm2\}\), so \(\|(V_y-I)\Psi\|\le2\|C_y\Psi\|/t\). Comparing the expectations of \(h_{x,L}\) in \(\Psi\) and in \(V_y\Psi\), using \(\|h_x\|=t\), gives
\[
 \|C_y\Psi\|\ \ge\ \tfrac12|\langle h_{x,L}\rangle|.
\]
This holds for arbitrary entanglement between the chains. For the physical half-filled vacuum the bond expectation is \(-2t/[L\sin(\pi/L)]\); a doubled state reproducing it has local row error at least \(t/[L\sin(\pi/L)]\to t/\pi\). Exact Hermitian gluing of all individual bonds instead puts the left marginal at zero mean energy. This rules out this particular local implementation of a reversed clock with the indicated vacuum. The bound leaves open coarse-grained constraints and a dynamical geometric contribution on the same links. [Microscopic test on thermal purifications and the doubled ground](scripts/tensor_entangled_vacuum_current.py)

The long-wavelength rows admit a stronger test. It allows **any Hermitian operator on the other systems**, with any spatial range and arbitrary entanglement. Keep the XX register in the fixed half-filled space and assume its one-body expectations are translation invariant. Set \(p=\pi/2-\pi/L\), \(k=2\pi n/L\) with fixed \(n\ge2\), \(n<L/2\). Use the Hermitian clock mode \(A_n=B_L(h_k+h_{-k})/2\) and the Hermitian witness
\[
 Y=i(c_{p+k}^\dagger c_p-c_p^\dagger c_{p+k}).
\]
It has norm one. The transition \(c_{p+k}^\dagger c_p\) and its adjoint occur in \(A_n\) with coefficient \(a_n=L\sin((n-1)\pi/L)/(4\pi)\). Their commutator with \(Y\) measures the occupation difference. All other commutators contribute off-diagonal one-body terms, whose expectations vanish by translation invariance. Thus for **any** compensating Hermitian generator \(B\) commuting with \(Y\), Cauchy–Schwarz gives
\[
 \|(A_n-B)\Psi\|\ \ge\ 
 \tfrac12|\langle[A_n-B,Y]\rangle|
 =a_n|\langle n_p-n_{p+k}\rangle|.
\]
The finite-size vacuum occupation difference is one, so the lower bound tends to \((n-1)/4\) in the same long-wavelength normalization that gives a finite stress-tensor matrix element. For \(n=2\) this is \(1/4\). The bound also applies to entangled states retaining that limiting edge contrast. A state reproducing only local bulk energy can have a different edge contrast. The witness is a delocalized but explicitly specified momentum-pair coherence.

Consequently a physical clock constraint \(A_n+G_n\) with row error tending to zero on a vacuum with that contrast must have \(\langle[G_n,Y]\rangle/(2i)\to-(n-1)/4\) in the conventions above. This supplies a signed, measurable matrix element that a candidate matter–geometry interaction must generate. Cancellation of a central term between independent clock sectors alone cannot supply it. The ten-site calculation checks the witness using Jordan–Wigner signs in the actual spin basis. [Long-wavelength witness check](scripts/tensor_entangled_vacuum_current.py)

A finite ring can supply exactly the missing signed response if the clock couples distant segments that carry equivalent low-energy momenta. Its failure on a traveling excitation, and a separate test allowing local composite fermions, distinguish two ways of changing the measurable clock. [Folded vacuum clock](FOLDED_FERMI_VACUUM_CLOCK.md) · [Local interacting-clock test](DRESSED_FERMI_VACUUM_WARD.md)
