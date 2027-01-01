# What a stationary microscopic vacuum can generate

The spatial momentum of mobile matter supplies a direct test of the [six-component source coupling](SIX_COMPONENT_CAUSAL_EXCHANGE.md). Making the sources quantum operators changes the constraint algebra. There is also an obstruction even if the correct algebra is imposed independently. A smooth positive Hamiltonian at a stationary minimum on the full canonical phase space cannot itself be the unreduced unit-lapse generator of that algebra if a longitudinal shift moves the flat configuration. Both statements have explicit finite-mode witnesses.

## Two noncommuting quantum matter sources

For one vector constraint row smeared with a real spatial profile \(f\), write the literal proposed annihilation condition as \(A_f=b_f-i\gamma j_f/\sqrt2\). Here \(b_f\) is a linear combination of the original commuting collective spin lowerers, \(j_f\) is the Hermitian momentum of independent matter, and fixed-box normalization and the vector gain are included in \(\gamma\). On the common polynomial domain
\[
 [A_f,A_h]=-\tfrac12\gamma^2[j_f,j_h],\qquad
 [A_f,A_f^\dagger]=[b_f,b_f^\dagger]\le C_f I .
\]
For finite spins \(C_f\) can be chosen as the squared Euclidean norm of the smearing row, independent of the block capacity. Each cell's commutator of a linear combination of flavor lowerers with its adjoint is bounded above by the squared coefficient norm, and the normalized collective operator sums independent cells.

For an explicit scalar matter calculation take a periodic lattice, a single spatial axis, an antisymmetric derivative \(D\) with symbol \(i d(p)\), and \(j_f=-G(M_f D)\), where \(G(A)=\tfrac12(\pi^t A\phi+\phi^t A^t\pi)\) and \(M_f\) multiplies by \(f\). Choose \(f=\cos(qx),\ h=\sin(qx)\) with allowed lattice wave number \(q\). Direct shift multiplication gives
\[
 [M_fD,M_hD]|p\rangle=i\tau(p)|p\rangle,\qquad
 \tau(p)=\tfrac12 d(p)[d(p+q)-d(p-q)] .
\]
The canonical quadratic generators satisfy \([G(A),G(B)]=iG([A,B])\). The resulting matter commutator has, up to the spatial momentum sign convention, magnitude \(|\sum_p\tau(p)n_p|\) after division by \(i\), on the Fourier Fock basis of the free real scalar. Since \(\tau\) is odd, there are no pair or vacuum terms. On a fixed low-momentum particle, \(\tau(p)\to qp\) for a derivative tending to the ordinary one. A right-moving and a left-moving one-particle packet give opposite signs.

For a normalized joint state put \(x=\|A_f\psi\|^2+\|A_h\psi\|^2\), \(s=\gamma^2|\langle[j_f,j_h]\rangle|/2\). Cauchy–Schwarz and the self-commutator bounds give
\[
 s\le\sqrt{x(x+C_f+C_h)},\qquad
 x\ge\frac{\sqrt{(C_f+C_h)^2+4s^2}-(C_f+C_h)}2 .
\]
At fixed box and fixed gains a nonzero momentum witness therefore costs a strictly positive row error even at arbitrarily large capacity. Exact common annihilation would imply \([j_f,j_h]\psi=0\) as a vector equation. This bounds the absolute positive penalty for the unchanged rows. Claims about excitation energies above a possibly divergent interacting ground energy require separate vacuum estimates. A sourced classical c-number check has identically zero matter commutator.

A local correction of order \(\gamma^2\) can cancel a particular pair of smearings. There is a stronger test of keeping all the rows mutually commuting. Choose a translation \(f=e_x\) and the rigid rotation \(h=(-y,x,0)\) within a large interior patch, with smooth tapers outside it. Both native symmetrized gradients vanish in the patch, including for staggered differences of affine functions with the appropriate component placements. Hence their unsourced rows have no support near a scalar coordinate deep in the patch. For any finite-range local order-two row corrections, the terms \([b_f,K_h]+[K_f,b_h]\) have zero commutator with that coordinate if it is sufficiently far from the collar. The order-one matter rows have instead the nonzero coefficient operator
\[
 [D_x,-M_y D_x+M_x D_y]=[D_x,M_x]D_y .
\]
At the center it is the centered cosine average in \(x\) times the ordinary centered derivative in \(y\) for nearest-neighbor matter. Thus local higher corrections with these same leading rows cannot restore *Abelian* closure for all smearings. A non-Abelian spatial constraint is a concrete alternative. The affine tensor transport law and its nonlinear metric coordinates can be classified at the continuum level. [Spatial tensor transport](SPATIAL_TENSOR_TRANSPORT.md)

## Positive energy and the normal-deformation bracket

Work on an unreduced canonical phase space with a nondegenerate symplectic form \(\Omega\). Make the following assumptions explicit.

* There is a flat point \(z_0\) on the first-class constraint surface, and the unit-lapse Hamiltonian vector field \(W_1=X_{H[1]}\) vanishes at that point.
* The brackets of the differentiable generators agree to first order on the constraint surface with the hypersurface deformation brackets. There are no uncancelled central or boundary terms. At least one gradient shift \(u=V_{\nabla N}(z_0)\) is nonzero.
* The Hamiltonian is twice differentiable in the unreduced canonical variables, with finite Hessian on the tested variations. In an infinite-dimensional formulation use a common invariant domain on which these variations and pairings exist.

Write \(v=W_N(z_0)\), \(L=dW_1|_{z_0}\), \(H''=d^2H[1]|_{z_0}\). Up to a choice of bracket sign the normal-normal bracket demands \(Lv=u\). Stationarity removes the second term of the vector-field commutator at \(z_0\). The spatial-normal bracket for the constant lapse gives \(Lu=0\). Derivatives of the metric in the smearing of a spatial constraint multiply that constraint and vanish on its zero set. First-class closure on this surface also says that the anchors are isotropic, in particular \(\Omega(u,v)=0\). It follows from canonical Hamiltonian evolution that
\[
 H''(v,v)=\pm\Omega(Lv,v)=0.
\]
If \(H''\) were positive semidefinite, then \(H''(v,w)=0\) for every \(w\). Indeed positivity on \(w+t v\) requires a linear polynomial in \(t\) to stay nonnegative on the whole real line. Nondegeneracy of \(\Omega\) would give \(Lv=0\), contradicting the nonzero shift. This argument uses no action ansatz, dispersion or spatial derivative expansion. The Lean 4.28 kernel checked the bilinear implication using the standard axioms. The physical bracket and stationarity hypotheses enter explicitly. [Lean statements and proof](UnifiedTheory/Audit/KFFlatVacuumLapseObstruction.lean)

More is forced. For \(r\) independent output shifts \(u_i=Lv_i\), the Hessian vanishes on all pairs \((v_i,v_j)\). Pair the independent shifts with symplectic dual vectors \(w_j\) to obtain a restricted matrix of the form \(\left(\begin{smallmatrix}0&I\\ I&C\end{smallmatrix}\right)\). Congruence gives signature \((r,r)\). Adding positive squares of the first-class constraints leaves the zero quadratic form and all its pairings with each \(v_i\) unchanged at \(z_0\), since the first derivatives of these constraints vanish on all gauge anchors. Gauge-fixing terms can change the pairings.

For the native tensor directions consider \(k\parallel e_z\). A scalar lapse displaces \(p\) in the transverse trace direction \((xx+yy)/\sqrt2\) and a longitudinal shift displaces \(q_{zz}\). With conventional anchor normalization the rotationally invariant zeroth-derivative map from momenta to velocities is forced to be \(A p=2p-I\operatorname{tr}p\): it maps \(\mathrm{Hess}\,N-I\Delta N\) to \(2\mathrm{Hess}\,N\). In the orthonormal \((zz,(xx+yy)/\sqrt2)\) subspace its matrix is \(\left(\begin{smallmatrix}1&-\sqrt2\\-\sqrt2&0\end{smallmatrix}\right)\). No finite positive addition to the first diagonal entry from a squared momentum constraint removes its negative determinant. The obstruction is already present at a nonzero wave number. It coexists with a positive two-polarization wave energy on the reduced phase space.

A real Hamiltonian flow whose linear generator also preserves a fixed positive compatible complex structure is skew-adjoint for the induced metric. The two bracket requirements would imply \(\|Lv\|^2=-\langle v,L^2v\rangle=0\). Even in a sequence of such regulators the normalized anchors obey
\[
 \|u\|^2\le\|u\|\,\|Lv-u\|+\|v\|\,\|Lu\|.
\]
This tests the proposal to keep the physical small-oscillation evolution number preserving on these directions.

For positive real Hamiltonians without this complex-linearity condition, singular limits matter. For two canonical pairs take \(H_\epsilon=(\sqrt\epsilon\,p_1+p_2/\sqrt\epsilon)^2/2\). Then \(L_\epsilon\partial_{p_1}=\epsilon\partial_{q_1}+\partial_{q_2}\) and \(L_\epsilon\partial_{q_2}=0\), while the stiffness of \(p_2\) tends to infinity. This approximates the tested anchor relations on selected directions without a smooth limit on the full tangent space. Conversely if \(H''_\epsilon(v,v)\to0\) while \(H''_\epsilon(v,w)\to b\ne0\), positivity forces \(H''_\epsilon(w,w)\ge |H''_\epsilon(v,w)|^2/H''_\epsilon(v,v)\to\infty\). Bounding that independent dual response distinguishes a regular unreduced limit from a singular constraint reduction.

A reduced physical Hilbert space can have a positive Hamiltonian. In GR, a gauge lapse generator and a positive physical or boundary energy serve different purposes. Here a microscopic derivation must exhibit how that distinction arises or demonstrate the required singular reduction, while retaining the measured matter exchange. [Finite-mode commutator, signature and singular-limit checks](scripts/tensor_flat_vacuum_lapse_test.py)

Four neighboring momentum rows also give a fixed-coupling lower bound on their total squared error, uniform over normalized matter and spin states. [Four-site proof](SPATIAL_CURRENT_ROW_FLOOR.md)
