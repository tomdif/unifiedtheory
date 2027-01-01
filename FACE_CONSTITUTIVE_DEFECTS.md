# The face Hamiltonian in the nonradiative channels

The autonomous flat-link face model and the ADM action differ by explicit trace, rotation, and torsion squares. These differences start at fourth order on a symmetric first-order TT field with constant lapse and zero shift, even off the graviton mass shell. The same terms contribute already at quadratic order on other polarizations. This accounts for the three-wave agreement and gives a local test for an independent mechanism that could repair the off-shell dynamics. [Positive face lattice and helicity test](FACE_FLUX_TIDAL_RESPONSE.md) · [Known coframe torsion identity in the spin program](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#one-spin-susceptibility-for-kinetic-and-intrinsic-spatial-curvature)

## Exact spatial defect

Use the oriented coframe matrix \(e_{ia}\), metric \(q=ee^T\), \(v=\det e>0\), and raw face coordinate \(b=v e^{-T}\). In a parallel gauge for the flat internal spin connection define \(t_{abc}=e_b^i e_c^j(\partial_i e_{ja}-\partial_j e_{ia})\), \(Z_{ad}=\epsilon_{dbc}t_{abc}/2\), \(V_b=t_{aab}\), and \(p=\mathrm{tr}Z\). The coarea divergence is \(\partial_i b^i{}_a=-vV_a\); the coframe curl has squared norm \(\|Z\|^2\) in the orthonormal frame. With lapse \(N\) the raw face spatial density is \(H_{\rm face,sp}=Nv(\|Z\|^2+|V|^2)/2\).

The contraction \(T=t_{abc}t_{abc}/4+t_{abc}t_{cba}/2-|V|^2\) obeys \(R=-T+2v^{-1}\partial_i(vV^i)\), \(V^i=e_a^iV_a\). Its irreducible weights are \(T=\|Z_{\rm STF}\|^2-\|Z_{\rm skew}\|^2-p^2/6\), and \(|V|^2=2\|Z_{\rm skew}\|^2\). Consequently
\[
 H_{\rm face,sp}-NvT/2=Nv\big(|V|^2+p^2/4\big).
\]
The exact potential \(-\int NvR/2\) follows on a closed slice by **subtracting** these two torsion squares and **adding** \(\int v V^i\partial_i N\). On an open slice the boundary flux must also be included. The lapse-gradient term contributes at the order at which the scalar constraint is measured. These are nonlinear identities for every smooth nondegenerate triad; the teleparallel curvature identity itself predates this model. [Maluf and da Rocha-Neto](https://arxiv.org/abs/gr-qc/0002059)

In a symmetric flat perturbation \(e=I+\epsilon h\), \(p^{(1)}=0\) by the antisymmetric epsilon tensor and \(V^{(1)}=0\) by transversality and tracelessness of \(h\). Both spatial defect squares are therefore \(O(\epsilon^4)\). This is a statement about the unmarked bulk action at constant lapse. At variable lapse one must retain the displayed divergence.

## Exact temporal and canonical defects

Use \(F=e^{-1}(\partial_t-\mathcal L_\beta)e/N\) in a temporal parallel gauge, with shift \(\beta\). Its symmetric part \(K\) is the orthonormal extrinsic curvature, \(A=\operatorname{skew}F\) is the frame angular velocity and \(\theta=\mathrm{tr}F\). The coarea rate is \(Y=b^{-1}(\partial_t-\mathcal L_\beta)b/N=\theta I-F^T\). Here \(b\) transforms as a spatial vector density of weight one. Directly,
\[
 L_{\rm face,kin}=Nv\|Y\|^2/2,\qquad
 L_{\rm face,kin}-Nv(\|K\|^2-\theta^2)/2=Nv(\theta^2+\|A\|^2/2).
\]
For symmetric TT perturbations both \(A\) and \(\theta\) start at second order. An auxiliary temporal rotation can eliminate \(A\) by minimization; positive projection of velocity squares can at most remove the volume cost, while the ADM trace eigenvalue is negative. [Finite optical experiment distinguishing the trace inertia](COAREA_WAVE_OPTICAL_FOCUSING.md)

In raw canonical variables write \(J=b^T\Pi/v\). The corrected kinetic Lagrangian is \(Nv(\|\operatorname{sym}Y\|^2-(\operatorname{tr}Y)^2/2)/2\), so the primary rotational Gauss constraint is \(\operatorname{skew}J=0\) and \(\operatorname{sym}Y=J-(\operatorname{tr}J)I\). On the Gauss surface,
\[
 H_{\rm kin}=\frac{Nv}{2}\big(\|J\|^2-(\operatorname{tr}J)^2\big).
\]
This differs from the raw kinetic Hamiltonian by one negative square. Indeed \(q=(\det b)b^{-T}b^{-1}\) and \(\Pi:\delta b=\pi:\delta q\) give \(J=(\pi:q)I/v-2v b^{-1}\pi b^{-T}\). Substitution yields \(H_{\rm kin}=N[2\mathrm{tr}((q\pi)^2)-(\mathrm{tr}(q\pi))^2]/v\), with the TT normalization used here.

Adding the corrected spatial potential gives the ADM Hamiltonian on this reduced phase space. The ordinary momentum generator is \(\int\Pi:\mathcal L_\beta b\). Its density in face coordinates is \(\partial_j(\Pi_i^a b^j{}_a)-b^j{}_a\partial_i\Pi_j^a\), assuming no boundary term. The ADM lapse and momentum equations require varying lapse and shift as multipliers, an additional dynamical requirement. A detector measuring the energy for prescribed lapse cannot impose that equation by measurement alone.

## A ground-energy detector and its limitation

On the rotational Gauss surface at unit lapse the required Hamiltonian correction is \(-v|X|^2\), where \(X=(V_1,V_2,V_3,p/2,\mathrm{tr}J/\sqrt2)\). For commuting classical controls a finite gapped detector can produce it. At each cell use a blank, an excited triplet and two singlets (scalar and pseudoscalar if parity is imposed). With \(y=(\sqrt\Delta,-X)\) the Hermitian matrix \(\Delta I-yy^T\) has ground eigenvalue exactly \(-|X|^2\) and five excited energies \(\Delta\). Its input-dependent excited block is part of this design. With only a linear hopping \(\sqrt\Delta X\) from the blank into a block at \(\Delta\), the same shift holds to second order in \(X\). Multiplying by the cell volume realizes the appropriate density; the clock-gradient cross term is separate. For positive \(N\), it can equivalently be included by the square completion \(-Nv|V-\nabla\log N/2|^2+Nv|\nabla\log N|^2/4\) in orthonormal components.

The rank-one construction has a stronger **single-cell quantum** version. For bounded operators \(X_i\) on the slow Hilbert space \(\mathcal H\), define \(U\psi=(\sqrt\Delta\psi,-X_1\psi,\ldots,-X_5\psi)\). Then \(U^\dagger U=\Delta I+\sum_i X_i^\dagger X_i\), so \(W=U(U^\dagger U)^{-1/2}\) is an isometry. For the local register Hamiltonian \(H_*=\Delta I-UU^\dagger\) one has
\[
 H_*W=-W\sum_i X_i^\dagger X_i,\qquad
 H_*|_{(\operatorname{ran}W)^\perp}=\Delta I .
\]
The entire band has nonpositive energy and is separated from its complement by at least \(\Delta\). No commutativity among the five spin or momentum controls is required. The excited-to-excited matrix entries include the ordered products \(-X_iX_j^\dagger\). For a finite regulator all these operators are bounded. Registers on overlapping stencils need not have compatible band embeddings. An independent slow Hamiltonian may also mix the two bands. The single-cell result proves the signed constitutive operator on the indicated band and does not prove a common many-cell vacuum or a nonlinear constraint algebra.

The five coefficients can also be measured in the ground of an actual four-spin cell. Use two antiferromagnetic dimers \(H_0=J(P_{t,12}+P_{t,34})\), \(J>0\), with product singlet ground. For \(D_{ij}=S_i-S_j\), define
\[
 C=2S_1\times S_2,\qquad O_s=D_{12}\cdot D_{34}/\sqrt3,\qquad
 O_t=i[H_0,O_s]/(2J).
\]
Each component of \(C\) makes a normalized one-triplet excitation at energy \(J\). The two scalar ports make the same normalized spin-zero pair of triplets at energy \(2J\), with a relative phase of \(i\). For real commuting controls the drive \(\epsilon\sqrt J[V\cdot C+(p/\sqrt2)O_s+(\mathrm{tr}J_{\rm face}) O_t]\), where \(J_{\rm face}=b^T\Pi/v\), therefore has the true ground-energy change \(-\epsilon^2|X|^2+O(\epsilon^3)\). The five-by-five susceptibility follows from directly diagonalizing the sixteen-dimensional physical matrix. The microscopic port choices distinguish the torsion pseudoscalar from the momentum trace using a phase; a single unused singlet cannot assign them distinct unitary parity labels. Two cells with conjugate quadratures and half the total strength can implement a parity exchange of the copies with appropriate scalar signs and cancel the mixed commutator at second Schur order. Commuting-control ground response alone does not cover moving operator-valued slow fields.

This controlled measurement does not establish a positive physical vacuum for **dynamical** conformal momentum. Homogeneous \(J=jI\) gives kinetic energy \(-3Nvj^2\) after correction. A conventional unconstrained Hamiltonian has no strict flat ground in this direction. In the ADM theory it is a constraint generator. Quantum face momenta and torsion controls need not commute; the finite classical-control eigenvalue identity cannot be substituted into a dynamical quantum Hamiltonian without analyzing that coupling. The detector couplings, the physical clock, and the gauge reduction are additional inputs.

## Frame relaxation fails even on exact vacuum data

Fix a smooth nonflat spatial metric on a bounded connected patch with smooth boundary, uniformly nondegenerate on its closure. Even the infimum of the raw, positive spatial energy over all of its oriented orthonormal coframes, in the flat-connection parallel gauge, is strictly positive. All coframes have bounded pointwise norm in a coordinate chart. Cartan's torsion-free equations determine the Levi-Civita connection coefficients in a specified frame by a fixed linear combination of the coefficients of \(de^a\); in particular \(|\nabla e|\le C|de|\) with the metric norms. If a sequence had energy tending to zero, then \(\nabla e\to0\) in \(L^2\). Its coordinate \(H^1\) norm is bounded. Compactness gives a strongly \(L^2\)-convergent subsequence and, almost everywhere along a further subsequence, a limiting orthonormal coframe. It is distributionally parallel. The smooth first-order equation for a parallel frame bootstraps to smoothness, and its three independent parallel covectors force the full Riemann tensor to vanish. This contradicts the prescribed curvature. A lapse bounded below on a smaller curved interior patch gives the same strict obstruction there.

There is also a quantitative bound requiring no minimizing sequence. Regard the spatial curvature as an endomorphism-valued two-form \(\mathcal R\). Pick \(0\le\chi\in C_c^\infty\) in the curved interior and set \(W=\chi\mathcal R\), \(m=\int\chi|\mathcal R|^2\), \(a=\|\nabla W\|_2\), \(b_*=\|W\|_\infty\), with all norms and volumes taken in \(q\). Let \(E\) be the unweighted raw spatial energy in the patch. In an orthonormal frame dualizing the two antisymmetric indices of the spin connection gives a matrix \(L\) with \(Z=\pm[(\mathrm{tr}L)I-L^T]\) up to transpose conventions. Hence \(D=\int|\nabla e|^2=2\int|L|^2\le 2\int|Z|^2\le4E\). For each frame covector, viewed as a degree-zero section of the cotangent bundle, \((d^\nabla)^2 e^a=\mathcal R e^a\). Test against \(W e^a\), integrate by parts and sum over the frame. Cauchy–Schwarz and contraction of at most three spatial indices give \(m\le3(a\sqrt D+b_*D)\le6a\sqrt E+12b_*E\). Thus the explicit frame-independent lower bound is
\[
 E\ \ge\ \left(\frac{2m}{6a+\sqrt{36a^2+48b_*m}}\right)^2
\]
whenever \(m>0\). The constants are sufficient bounds.

For example, \(q=(1+ux)^4 I\), \(u\ne0\), on a box where \(1+ux>0\), and \(K=0\) satisfy the vacuum scalar and momentum constraints. The conformal factor is harmonic, so \(R=0\), yet \(\mathrm{Ric}|_{x=0}=u^2\operatorname{diag}(4,-2,-2)\). In the unrotated triad the raw face potential per coordinate volume is exactly \(12u^2\) throughout the box. The compactness result rules out recovering zero energy by increasingly rapid frame rotations. This example is local; it requires no choice of source at a global asymptotic boundary. On any open set where both spatial torsion defects vanish, the curvature identity instead gives \(R=-\|Z_{\rm STF}\|^2\le0\). Maximal vacuum data have \(R=\|K\|^2\ge0\), so the zero-defect condition there implies both zero extrinsic curvature and a locally flat coframe.

The checker independently evaluates the raw flux energy, full-index torsion scalar, face velocity and canonical cotangent formulas on general nonsymmetric coframes; it also checks the detector spectrum and the exact scalar-flat example. [Reproduce the checks](scripts/tensor_face_constitutive_defects.py)
