# A moving matter probe measures the angular momentum of the tensor wave

There is a real on-shell experiment in which treating the tensor wave as six independent scalar fields misses an entire long-range contribution. Reverse the transverse motion of a massive scalar scattering off a circularly polarized wave, keeping the incoming and outgoing wave momenta fixed. The part of the transition amplitude that changes sign has a simple pole in the spatial momentum transfer. Its coefficient follows from an independently measurable operator on the original four-spin cell.

## From the cell rotation to a spatial current

Each active cell has a scalar vacuum, a second singlet, and a spin-two quintet. Its exact internal rotation generator is the sum of the four spin-one-half generators; the block generator adds these over its cells. On the symmetric occupation chart it is precisely the number-preserving flavor generator \(d\Gamma(J_i)\), including at finite capacity. The two singlets carry zero spin. The [native spin construction](SPIN_BLOCK_WAVE_PARENT.md) specifies the representation. Identifying its rotations with physical spatial frame rotations is a further input.

Let \(v(x)\) be the shift driving a local momentum measurement. A rigid rotation \(v=\boldsymbol\Omega\times x\) rotates a tensor's two polarization indices as well as its argument. The odd-parity axial vector constructed isotropically from one spatial derivative of \(v\) is proportional to \(\nabla\times v\). Calibration on a rigid rotation fixes the coefficient to \(1/2\). Thus the rotational part of the generator has matrix elements of
\[
 \frac12\int (\nabla\times v)\cdot S\,d^3x
 =\int v\cdot j_{\rm spin}\,d^3x,\qquad j_{\rm spin}=\tfrac12\nabla\times S ,
\]
where \(S\) denotes the density of cell angular momentum. On the lattice one can center the differences of the local spin operators. This defines a strictly local, Hermitian correction to the spatial current. It has zero total translation charge. Its integrated angular momentum is \(\int S\) for localized samples, by integration by parts. The coefficient was calibrated with rotations independently of any gravitational amplitude. A microscopic model must still couple its shift to that measured rotation.

## Elastic polarization measurement

Use units with the common wave speed equal to one. The incoming and outgoing wave three-momenta are \(k_1=(-q/2,0,p)\) and \(k_2=(q/2,0,p)\) at equal energy \(\omega=\sqrt{p^2+q^2/4}\). Put \(c=p/\omega\), \(s=q/(2\omega)\), and use spin \(2\sigma\), \(\sigma=\pm1\). The polarization vectors are \(t_{1,2}=(c,i\sigma,\pm s)/\sqrt2\), and the unit tensor polarizations are \(t_a t_a^t\). The spin-zero orbital current \(-P_{ab}\partial_y Q_{ab}\) has identically zero transition matrix element in this experiment. Both external wave momenta have zero \(y\) component. The spin generator instead gives
\[
 V\langle k_2,2\sigma|S_z(0)|k_1,2\sigma\rangle
 =\overline{t_2t_2^t}:J_z(t_1t_1^t)=2\sigma c^3,\qquad
 V\langle j_{{\rm spin},y}(0)\rangle_{21}=i\sigma q c^3 .
\]
Here the matrix elements use unit box normalization and spatial dependence \(e^{-iqx}\). The oscillator position and momentum terms have reciprocal normalization at equal energy. Equivalently, Bogoliubov creation and annihilation contributions to this antisymmetric internal generator combine with coefficient one at equal frequency. A direct four-qubit calculation uses the coherent quintet eigenstates \(|t\rangle=|\chi\rangle^{\otimes4}\) with spinor axes along the two wave directions. Three spectator overlaps each give \(c\) and the remaining spin insertion gives \(\sigma/2\). Summing over the four possible insertions gives the same \(2\sigma c^3\).

For the native canonical wave at nonzero lattice spacing one uses its staggered momenta and the site phases of its six Cartesian components, then the actual cell spin matrix in the unstaggered basis. The centered curl uses \(\sin(aq)/a\). The resulting form factor converges to the displayed value. For the collective spins at fixed box and positive pin, equal-time matrix elements on the prepared wave states can be recovered before taking the spatial limit. On the finite-particle cutoff \(N\le K_R\), the exact block generator is the canonical flavor generator restricted to the occupation chart, has norm \(O(K_R)\), and the recovery similarity differs from the identity by \(O(K_R^2/R)\). Take \(K_R=\lfloor R^{1/8}\rfloor\); both the comparison error and the tails of the pinned squeezed wave states vanish. This is a matrix element of a proposed current measurement on those states. It is distinct from a fixed-coupling scattering limit of the full spin Hamiltonian. [Finite-spin recovery argument](FINITE_SPIN_STATIC_GAUSS.md)

## Comparison with physical graviton–scalar scattering

Give the scalar incoming and outgoing three-momenta \((q/2,u,0)\), \((-q/2,u,0)\), at energy \(E=\sqrt{m^2+u^2+q^2/4}\). Total energy and momentum are conserved. Antisymmetrizing in \(u\) selects the scalar's transverse transition current \(j_y=u\) in box-normalized units with the volume factor stripped. Its stress and density are even in \(u\), including \(T_{xy}=0\). In the static channel of the [six-component constraint exchange](SIX_COMPONENT_CAUSAL_EXCHANGE.md), the mixed kernel of two transverse currents is \(+2g^2 j_1\cdot j_2/q^2\). Inserting the separately calibrated spin rotation therefore gives an odd part \(+2i g^2\sigma u c^3/q\). The common leading even kernel is \(-g^2 E\omega/q^2\), using the forward energy and momentum charges of the wave and scalar. With the difference and sum taken between the same wave states,
\[
 \lim_{q\to0}\frac{1}{i q}
 \frac{\mathcal M(u)-\mathcal M(-u)}{\mathcal M(u)+\mathcal M(-u)}
 =-\frac{2\sigma u}{p\sqrt{m^2+u^2}} .
\]
The comparison assumes that matter and wave feed the momentum and energy ports with the same normalization. A source that treats each polarization as a scalar loses the odd pole. Analytic local contact terms and crossed massive propagators regular at this forward configuration cannot supply it. Additional interactions mediated by massless fields must be tested separately. A common polarization-phase convention cancels in the ratio. The odd part is imaginary in this convention, so its sign requires a coherent amplitude measurement, not an unpolarized cross section.

As an independent comparison use the complete Einstein tree for a minimally coupled scalar. Its scalar electrodynamics polarization factor is squared. Using signature \((+---)\), denote the scalar momenta by \(P_1,P_2\) and the wave four-momenta by \(K_1,K_2\). The factor in brackets in equation (4.3) of the source below is
\[
 \frac{(t_1\cdot P_1)(\bar t_2\cdot P_2)}{P_1\cdot K_1}
 -\frac{(t_1\cdot P_2)(\bar t_2\cdot P_1)}{P_1\cdot K_2}
 -\bar t_2\cdot t_1
 =1-i\sigma\frac{u q}{E\omega}+O(q^2),
\]
with purely spatial polarization four-vectors in these products. The prefactor is even in \(u\). Squaring gives exactly the limiting ratio above. In a test with \(p=1.4,u=0.63,m=1.1,\sigma=1\), the Einstein value at \(q=0.0125\) was \(-0.709992\), the spin-current pole estimate was \(-0.709946\), and the common limit is \(-0.709983\). This isolates the spin contribution to one long-range interaction. The remaining tensor cubic and the gravitational constraints require their own dynamics. [Gonzo and Ilderton, eq. (4.3)](https://arxiv.org/abs/2305.17166) · [Native rotation matrix, local stencil and amplitude checks](scripts/tensor_wave_spin_current.py) · [Independent tensor self-coupling test](SPIN_TWO_SELF_SOURCE_HELICITY.md)
