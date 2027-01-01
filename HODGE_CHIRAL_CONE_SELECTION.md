# A common rest-frame cone from a physical-time vacuum

A local quadratic Hamiltonian in three spatial dimensions can align the spatial propagation tensors and the rates of two independently specified sectors. A mass connects left and right Weyl modes. Each side also has two real scalar oscillators. The energies of occupied fermion levels and oscillator vacua cancel when the two propagation frames and their clock rates coincide. Diagonalization proves a strictly positive excess for a mismatch, under the rest-frame and clock assumptions below. The shared geometry remains free. This is a separate physical-time model from the four-space spectral vacuum. [Four-space vacuum](HODGE_VACUUM_CURVATURE.md)

## Local Hamiltonian and independent clocks

On a periodic cubic lattice of spacing \(a\) take \(p_i=\sin(ak_i)/a\) and \(m_k=m+(r/a)\sum_i(1-\cos ak_i)\), with \(m,r>0\). The latter is a Wilson mass, giving the other corners of the Brillouin zone masses of order \(1/a\). Choose independent real invertible coframe matrices \(E_A,E_B\), and set \(v_s=E_s p,\ \omega_s=(m_k^2+|v_s|^2)^{1/2}\). The two scalar copies per side have squared frequency \(\omega_s^2\) before clock normalization. This is local, with hopping over at most two lattice steps. The Weyl hopping uses \(\sigma\cdot v_s\); the off-diagonal mass also couples only near neighbors.

Allow positive rates \(N_s\) by weighting the first-order time terms of the unnormalized Weyl fields and scalar canonical pairs by \(1/N_s\), while holding their Hamiltonian quadratic forms and the mass link fixed in those variables. The scalar canonical momentum becomes \(P_s/N_s\), and the scalar vacuum then contributes \(N_s\omega_s\) per side. Canonical fermion normalization multiplies the two Weyl fields by \(\sqrt{N_s}\) when passing from canonical to original variables. It gives the physical single-particle matrix
\[
 h=\begin{pmatrix}
 N_A\,\sigma\cdot v_A & m_k\sqrt{N_A N_B}\,I_2\\
 m_k\sqrt{N_A N_B}\,I_2 &-N_B\,\sigma\cdot v_B
 \end{pmatrix}.
\]
At fixed constant rates this construction uses an ordinary positive Fock space with one physical time. The time densities may also be frozen slow parameters, with the canonical fast Hamiltonian at each parameter used to define their joint quantization. The geometric-mean clock weight thus follows from a stated microscopic symplectic prescription. Sharing a fixed mass quadratic form in the unnormalized variables, pairing the two boson dispersions with the corresponding Weyl hoppings, and omitting geometry-only forces are model inputs.

## Exact energy inequality

The full ground energy per mode is
\[
 e=N_A\omega_A+N_B\omega_B-\tfrac12\operatorname{Tr}|h|.
\]
The factor \(1/2\) follows by filling all negative levels and using \(\operatorname{Tr}h=0\). In \(h^2\) the diagonal entries are scalar two-spin blocks \(N_s^2|v_s|^2+m_k^2N_AN_B\). The off-diagonal block is \(m_k\sqrt{N_AN_B}\,\sigma\cdot(N_Av_A-N_Bv_B)\). The two squared eigenvalues, each twice degenerate, sum to a fixed number at fixed lengths. Their separation increases with \(|N_Av_A-N_Bv_B|\). Concavity of the square root shows that \(\operatorname{Tr}|h|\) is maximal when the two vectors are parallel in the same direction. This comparison includes a zero vector by continuity. In the parallel case each helicity has a two-by-two matrix of negative determinant. Summing the absolute eigenvalues gives the bound
\[
 \tfrac12\operatorname{Tr}|h|\le
 U=\sqrt{(N_A|v_A|+N_B|v_B|)^2+4m_k^2N_AN_B}.
\]
Writing \(B=N_A\omega_A+N_B\omega_B\), one finds
\[
 B^2-U^2=m_k^2(N_A-N_B)^2+
 2N_AN_B(\omega_A\omega_B-|v_A||v_B|-m_k^2)\ \ge 0 .
\]
The second term follows by Cauchy–Schwarz applied to \((|v_s|,m_k)\). Equality of the ground energy to zero requires \(N_A=N_B\), equal vector lengths, and equal directions wherever the vectors are nonzero. Conversely \(N_A=N_B,\ v_A=v_B\) gives zero. If every lattice direction is sampled (\(n\ge3\) sites on each axis), the complete ground energy vanishes exactly when \(N_A=N_B,\ E_A=E_B\). A connected graph of such physical matter and mass links locks all corresponding rest-frame coframes, with any common coframe still allowed. Each edge has its own fast fields.

At unit rates one can quantify the stiffness, writing \(D=\max_k\|h(k)\|\). Apply trace concavity to \(\sqrt{x}+x^2/(8D^3)\) under deletion of the off-diagonal spin blocks in \(h^2\). The Hilbert–Schmidt norm squared of the deleted blocks is \(4m_k^2|v_A-v_B|^2\). Hence
\[
 e(k)\ge {m_k^2\over4D^3}|(E_A-E_B)p|^2,\qquad
 {E_{\rm vac}\over \#\mathrm{sites}}\ge {m^2\over8a^2D^3}\|E_A-E_B\|_{\rm F}^2 .
\]
For arbitrary positive rates the local expansion about \(N_{A,B}=N\pm n,\ v_{A,B}=v\pm u\) is
\[
 e={m_k^2 n^2\over N\omega}+{Nm_k^2|u|^2\over\omega^3}
       +O((|n|+|u|)^4),\qquad \omega^2=m_k^2+|v|^2 .
\]
This follows by expanding the eigenvalues of \(h^2\), or using their trace and determinant, and using side-exchange symmetry. The latter evenness also follows from the same squared spectrum. On a compact positive parameter chart the vacuum at fixed mesh has strictly positive transverse Hessian along the common-frame manifold. If the homogeneous \(N_s,E_s\) are quantized with a small kinetic energy \(-\epsilon^2\Delta/2\) in canonical variables, the true ground state concentrates on this manifold. A pair of independent smooth packets of width \(\sqrt{\epsilon}\) about an aligned interior point, tensored with its fixed fast vacuum, has energy \(O(\epsilon)\) at fixed lattice volume. The linear term averages to zero and the fast quadratic forms and their vacuum expectations are smooth. The fast ground inequality gives the matching bound on the expected squared transverse distance. This argument selects the equality of clocks and frames without enforcing equality in their allowed configuration space.

On the selected constant background the fermion and scalar branches have \(\omega_{\rm phys}^2=N^2(m^2+|Ek|^2)\) in the continuum limit. Their characteristic cone, read from the principal symbol of the field equations, is \(\omega_{\rm char}^2=N^2 k^TE^TE k\). The finite \(a\) massive dispersion includes the Wilson corrections. The individual side-by-side scalar and Weyl copropagation hypotheses do not predetermine equality between the two sides.

## Physical scope of the alignment

The ground-energy test keeps both sectors in a rest frame of the lattice. If independent affine shifts are allowed, the conclusion changes. At unit rates and equal spatial frames add \(\pm d I_2\) to the two sectors, \(d=b\cdot p\), and couple the scalar shifts to their momentum operators. At sufficiently small shift the change in vacuum energy is
\[
 2\sqrt{m_k^2+|v|^2}
 -\sqrt{m_k^2+(|v|+d)^2}
 -\sqrt{m_k^2+(|v|-d)^2}<0 \quad(d\ne0).
\]
The scalar vacuum has zero momentum and gives no restoring term. The aligned point is unstable to this allowed relative source if the source is minimized as an independent coordinate. If a common shift is required by a microscopic constraint, that constraint needs an independent derivation. With a different distribution of clock rates in the mass term, even relative lapse selection can disappear. [Clock prescriptions and independent shift calculation](CHIRAL_CLOCK_TEMPORAL_RESPONSE.md)

The spatial holonomy that transports spin in a curved background is another input. Naively replacing the constant coframe by position-dependent nearest-neighbor Weyl coefficients can charge energy even for a common rotating orthonormal frame on a flat metric. A curvature response in that implementation therefore also tests frame transport. On a prescribed common spacetime metric the aligned particles are four real scalars and a Dirac fermion, a positive matter sector that can enter induced gravity. A separately specified covariant matter completion can give a finite Newton coefficient. The alignment proof alone supplies neither that covariant completion nor a dynamical graviton. [Physical matter multiplets and stress test](HODGE_LORENTZIAN_STRESS_TEST.md)

The executable diagonalizes the physical hopping matrices for 700 independent frame/clock tests, a full \(5^3\) torus, and small perturbations in the frame, lapse and shift. On that torus the shared configuration gave a per-site energy of \(-2.1\times10^{-16}\) in floating point. Spatial and clock mismatches separately cost \(0.00507823\) and \(0.205054\). [Executable checks](scripts/tensor_chiral_cone_selection.py)

The coupled model has an independent operator test. Two smeared microscopic energy generators produce the selected spatial tensor in their long-wavelength commutator. Giving every coframe an independent on-site kinetic term still leaves the coframe fixed under the unprojected commutator, and the projected Einstein bracket requires a signed trace direction. [Microscopic lapse commutator and geometry test](CHIRAL_VACUUM_LAPSE_COMMUTATOR.md) · [Quantized link alignment and curved-frame check](CHIRAL_LINK_VACUUM.md) · [Curved matter completion](CURVED_CONE_PHYSICAL_MULTIPLETS.md)

Promoting a rigid relative displacement to a quantum rotor gives a different physical experiment. For homogeneous aligned frames its exact ground sector has zero mean relative translation velocity, and virtual particle–hole excitations add positive inertia. Extending this mechanical coordinate to a uniformly local change of time slice is open. [Quantum registration calculation and assumptions](CHIRAL_REGISTRATION_ROTOR.md)
