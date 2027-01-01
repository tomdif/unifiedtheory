# A tensor wave acting on its own polarization

The six-component spin model has a measured canonical transverse-traceless (TT) wave. Its shifted constraints can give Einstein exchange between prescribed conserved stresses. If the hard tensor polarizations are treated as scalar species when forming their own stress, the model predicts a four-wave pole with residue 120 in a normalization where Einstein gravity gives zero. For a probe with genuine spin transport, requiring the measured propagation to be the second variation of the same tensor's action determines the missing tidal coefficient in a specified two-derivative class. [Free wave limit](TENSOR_WAVE_VOLUME_LIMIT.md) · [Shifted-source response](SIX_COMPONENT_CAUSAL_EXCHANGE.md)

## The on-shell test

Write \(h_{ij}\) for the symmetric canonical wave coordinates. The derivative part of the stress of six independent scalar fields produces
\[
 I_2=h_{ij}(\partial_i h_{ab})(\partial_j h_{ab}).
\]
The trace part vanishes when the undifferentiated external field is TT. Sourcing the normal constraints with quadratic wave energy and momentum does not change this pure three-TT vertex. At cubic order a penalty cross term has a factor of a linear constraint on one external TT wave. In the hard reduction the induced normal displacement is of order \(g h^2\); its quadratic or symplectic cross term with a TT field vanishes by orthogonality at each momentum. These terms can affect four-wave interactions, including instantaneous spatial kernels.

Use temporal gauge and all-outgoing momenta \(p_i=(\omega_i,k_i)\), with \(\sum_i p_i=0\) and \(k_i^2=\omega_i^2\). Factor a circular TT polarization as \(e_i e_i^T\), with \(e_i^2=e_i\cdot k_i=0\). Products are analytic bilinear products without conjugation. Define cyclic contractions
\[
 a_i=(e_i\cdot k_{i+1})(e_{i+1}\cdot e_{i+2}),\qquad A=a_1+a_2+a_3.
\]
The completely polarized \(I_2\) equals \(2\sum_i a_i^2\). For \(I_3=h_{ab}(\partial_a h_{df})(\partial_f h_{bd})\), the two orderings with a fixed undifferentiated leg give \(-a_i(a_j+a_l)\). Consequently \(2I_3-I_2=-2A^2\) after polarization. In the on-shell Einstein cubic, the gauge-theory polarization sum is squared, giving the same \(A^2\) after stripping the common coupling and normalization. The spatial relation to the local tensor curvature vertex is also verified independently in the earlier Hamiltonian construction. [Bern and Grant](https://arxiv.org/abs/hep-th/9904026) · [Integrated curvature identity and existing positive square](TENSOR_WAVE_INTERACTIONS.md#using-the-waves-own-energy-and-momentum)

Take \(p_i=(\omega_i,t_i,it_i,\omega_i)\), with \(\omega=(1,1,-2)\), \(t=(0,1,-1)\). For \(r_i=t_i/\omega_i\) choose \(e_i=(1-r_i^2,-i(1+r_i^2),-2r_i)\). All three have \((k_i/\omega_i)\times e_i=i e_i\). The contractions are exactly \((-1,-1,2)\). The scalar-stress vertex gives \(\sum a_i^2=6\) and the Einstein vertex gives \(A^2=0\). Matching the zero fixes the relative coefficient of \(I_3\) if the \(I_2\) strength is calibrated and these are the two retained local contractions.

Real massless three-wave resonance is collinear. The noncollinear complex calculation tests the analytic pole of a four-wave amplitude. Here is one explicit factorization. Write \(n=k_3/\omega_3\) for the previous internal direction, \(e=e_3\), \(u=(1,i,0)\), so \(e\cdot u=2\). At the right vertex take the opposite internal momentum and external legs \((-1,-n-e)\), \((-1,-n+e)\), with polarizations \(u-2n-e\) and \(e\). The overall external helicities are three of one sign and one of the other. The three channel virtualities are \((0,2,-2)\), and the internal spatial momentum squared is 4. Exact stripped vertices are

| Internal polarization and subvertex | Six-scalar stress | Einstein |
|---|---:|---:|
| Left, \(e\) | 6 | 0 |
| Left, \(u\) | 32 | 64 |
| Right, \(e\) | 0 | 0 |
| Right, \(u\) | 80 | 16 |

The TT completeness relation pairs \(ee^T\) with \(uu^T\) with weight \(1/4\). The two residues are \((6\cdot80+32\cdot0)/4=120\) and \((0\cdot16+64\cdot0)/4=0\). The crossed channels, local quartics and hard instantaneous normal terms are regular at this pole. They cannot change its residue. A different analytic residue implies different amplitudes on real scattering kinematics for a local analytic tree theory; the quoted number uses complex momenta and unnormalized polarizations.

## A spin-transport measurement selects a tidal coupling

Take a separate TT background \(H\) and probe wave \(h\). Assume the background supplies \(q=I+gH\) to the inverse triad and the genuine torsion-free rotation of the two tensor indices. Use the symmetric frame. To first order, its inverse is \(I-gH/2\) and its spatial rotation is
\[
 (\Omega_m)_{bi}=\tfrac g2(\partial_i H_{mb}-\partial_b H_{mi}).
\]
The positive rough gradient square uses \(\partial_m h+[\Omega_m,h]\) in this frame. The linear volume term vanishes for TT backgrounds. In an orthonormal temporal gauge the time-frame rotation on the spatial indices vanishes at this order; the time derivative norm has no corresponding linear term. Allow the additional parity-even tidal response \(\alpha g R^{(1)}_{aibj}(H)h_{ab}h_{ij}\), with curvature convention
\[
 R^{(1)}_{aibj}(H)=\tfrac12(\partial_b\partial_iH_{aj}+\partial_j\partial_aH_{ib}
             -\partial_j\partial_iH_{ab}-\partial_b\partial_aH_{ij}).
\]
This is a specified probe family. In a spacetime-covariant completion, terms proportional to the spacetime Ricci tensor or scalar vanish on the tested free background. A preferred foliation permits additional response operators.

Mark leg \(i\) as the background. With unit coupling the inverse triad contributes \(-a_i^2\). The spin rotation contributes \(-2a_i(a_j+a_l)\). For example, one ordering of \(\mathrm{tr}[(\partial_m h_j)[\Omega_m(H_i),h_l]]\) gives \(-a_i(a_j+a_l)\), and exchanging the probes gives the same result. The tidal term contributes \(\alpha(a_j+a_l)^2\); this follows by contracting the four displayed Riemann terms with the two polarization dyads. The background-dependent probe vertex is therefore
\[
 V_i=-A^2+(1+\alpha)(A-a_i)^2.
\]
If the measurement is the Hessian of a single tensor action, its trilinear derivative on these external waves must be symmetric in all three arguments. On the equal-helicity example the three values of \((A-a_i)^2\) are \((1,1,4)\). Symmetry forces \(\alpha=-1\). At this value \(V_i=-A^2\) for **every** on-shell triple irrespective of which leg is called the background. The sign corresponds to the familiar Riemann curvature term \(-2R_{aibj}h_{ij}\) in a quadratic tensor operator with the usual overall factor \(1/2\) in its action. Symmetry of the three measurements selects the value here without using the Einstein vertex as a fitting target.

The homogeneous cubic of one field is one third of its linear-background quadratic probe action evaluated on that same field. Indeed \(S_3(h)=V(h,h,h)/6\), whereas the quadratic response on background \(H\) is \(V(H,h,h)/2\). Including that factor recovers the scalar-calibrated self-cubic \(g(I_3-I_2/2)\) on TT waves. A rough gradient square alone gives \(g(2I_3-I_2/2)\) after identifying its background and probe in the unsymmetrized expression. Its marked-leg responses fail the symmetry test.

The kinetic spin register already supplies the free pole. The test isolates the extra physics required from the microscopic vacuum: an independently measurable tensor-spin transport and tidal response with a common normalization and a response that is the Hessian of the same propagating field. A signed small plaquette holonomy can encode the curvature in a chosen lattice coupling. Deriving that coupling and its coefficient from the vacuum, as well as the higher vertices and the interacting continuum limit, remains open. The script verifies the three pieces separately from the raw tensor indices, tests on-shell helicity and factorization, and compares the scalar and tensor residues exactly. [Reproduce the calculations](scripts/tensor_spin_self_source_helicity.py)

A positive lattice interaction built from tensor flux through a face supplies the required on-shell tidal coefficient for each radiative helicity. [Flux construction and its longitudinal test](FACE_FLUX_TIDAL_RESPONSE.md)
