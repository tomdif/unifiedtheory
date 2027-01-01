# What two local advances of the microscopic clock generate

The same common spatial tensor that minimizes the chiral vacuum energy occurs in an independently computable commutator of its microscopic energy densities. The test distinguishes a shared spatial displacement, an internal rotation of the spin frame, and a residual term that mixes chiral sectors when their frames disagree. A second commutator shows which part of the gravity algebra still requires dynamics of the geometry. [Physical Hamiltonian and vacuum selection](HODGE_CHIRAL_CONE_SELECTION.md)

Work first in a fixed constant configuration in its rest frame. Absorb the two positive clock rates into the matrices \(F_s=N_s E_s\) and into the constant mass \(\mu=m\sqrt{N_A N_B}\). At long wavelengths the one-particle generator is \(h=-i A^j\partial_j+B\), where
\[
 A(\xi)=A^j\xi_j=
 \operatorname{diag}(\sigma\cdot F_A\xi,-\sigma\cdot F_B\xi),\qquad
 B=\begin{pmatrix}0&\mu I\\\mu I&0\end{pmatrix}.
\]
Choose the local time variation which weights the two ends of each spatial hopping by the arithmetic average of a real lapse profile \(f\). On the microscopic lattice this is \(\mathcal H_f=(fh+hf)/2\); its continuum expression is \(fh-iA(df)/2\). This distribution of bond energies is a model choice. For two profiles \(f,g\) put \(w=f\,dg-g\,df\), \(Q_s=F_s^TF_s\), \(v_s=Q_s w\). Direct multiplication gives the continuum identity
\[
 [\mathcal H_f,\mathcal H_g]=
 -\operatorname{diag}_{s=A,B}
 \left(v_s^j\partial_j+\tfrac12\partial_jv_s^j\right)
 -\tfrac14[A(df),A(dg)]-\tfrac i2\{B,A(w)\}.
\]
The first term comes from \(\{A^i,A^j\}/2=\operatorname{diag}(Q_A^{ij}I,Q_B^{ij}I)\); the antisymmetric part cancels the derivative acting on the spin matrices in the smeared generator. The trace derivative follows from the symmetric Hessians of \(f,g\). The displayed commutator and anticommutator are ordinary finite spin matrices. Its last block off the diagonal is proportional to \(\mu\,\sigma\cdot(F_A-F_B)w\). For a nonzero mass it vanishes for all smearing functions precisely when \(F_A=F_B\). A relative change of spin basis also transforms the mass intertwiner.

At the selected vacuum both sectors thus experience the same spatial vector \(v=Q(f\,dg-g\,df)\). The remaining matrix term rotates the spin frame. In constant geometry its generator is \(\tfrac18[A^i,A^j]\partial_i w_j=\tfrac14[A(df),A(dg)]\). The two scalar vacua per side have the same displacement from the canonical scalar-energy bracket. With \(H_f=\tfrac12\int f(\pi^2+Q^{ij}\partial_i\varphi\partial_j\varphi+\mu^2\varphi^2)\) in normalized common-time variables, one functional differentiation gives \(\{H_f,H_g\}=\int \pi v^j\partial_j\varphi\). Constant rescalings of canonical field and mass conventions preserve this result whenever the product of the temporal and spatial kinetic coefficients is \(Q\).

On each finite fermion lattice the un-normal-ordered many-body bilinears obey \([d\Gamma(A),d\Gamma(B)]=d\Gamma([A,B])\) exactly. For fixed Fourier inputs and smearing frequencies, the symmetric hopping vertex is \((h(k)+h(k+\xi))/2\). The Wilson mass correction is \(O(a)\) and the centered spatial slope differs by \(O(a^2)\) under refinement. The microscopic commutator therefore tends to the displayed action on each finite Fourier input. This calculation does not estimate a renormalized continuum stress commutator for all many-particle states.

A mixed-bracket test locates the missing gravitational degree of freedom even **at** the aligned minimum. Set \(Q=I\), \(f=1\), \(g=-\cos x\). Their bracket generates \(v=\sin x\,\partial_x\), with zero spin rotation. Write its action, up to the overall commutator sign, as \(D_v=v\partial_x+v'/2\). For a subsequent uniform time advance,
\[
 [D_v,h]=iA^x\big(v'\partial_x+v''/2\big).
\]
It acts nontrivially on smooth wave packets. The ADM mixed bracket for a dynamical geometry has \(\mathcal L_v 1=0\) and requires a zero total bracket. A physical relabeling must also transform the spatial coframe entering \(h\); otherwise this strain term survives. The finite vacuum proof produces the spatial tensor in the first commutator. A generator that transports the geometry as well as the matter, and a microscopic normal generator whose commutator produces its geometric momentum, remain to be derived.

Direct Fourier evaluation found errors below \(6\times10^{-15}\) in the continuum spin identities. The off-diagonal term was zero at alignment and \(0.67023\) in a mismatched example. The local Wilson matrices approached the stated continuum action under refinement. [Executable bracket checks](scripts/tensor_chiral_lapse_bracket.py)

## Quantizing the coframes and checking both brackets again

There is an exact finite-regulator obstruction for a natural local dynamical extension. Give each site commuting geometry coordinates \(e_x\) with independent slow kinetic term \(T_x\) involving their conjugate momenta. Set
\[
 C_f=\sum_x f_x\,[T_x+H_x(e_x)] .
\]
Here \(H_x\) can act on fast fields at multiple neighboring sites but its dependence on slow coordinates is confined to \(e_x\). This includes a real Weyl hopping energy density linear in the coframe at its base site and an oscillator gradient energy \(\|E_x\nabla\varphi\|^2\) based there. For constant geometries the model can use the same dispersion as the chiral selector. Assume \(T_x\) commute at distinct sites and act only on their own slow variables. For bounded finite matrices, or on a common smooth core,
\[
 [C_f,C_g]=\sum_{x,y} f_xg_y[H_x,H_y],
 \qquad [[C_f,C_g],e_z]=0 .
\]
The coincident-site cross terms cancel exactly; the other slow–fast cross terms vanish by locality of the slow-coordinate dependence. Thus even after these geometry variables have been quantized, the two-advance commutator leaves every microscopic coframe coordinate fixed. A spatial deformation of a coframe generally has a nonzero derivative-of-displacement term even on constant flat geometry. This supplies an exact obstruction in this class of energy assignments.

Projection onto geometry-dependent fast vacua changes the question. With projector \(P\),
\[
 [PC_fP,PC_gP]=P[C_f,C_g]P-PC_f(1-P)C_gP+PC_g(1-P)C_fP .
\]
The two intermediate-excitation terms can produce a geometric response. A minimal example has \(H_1=e_1\sigma_z\) and \(H_2=e_2\sigma_x\). With \(r=\sqrt{e_1^2+e_2^2}>0\), the instantaneous negative eigenstate gives \(\langle H_1\rangle=-e_1^2/r,\ \langle H_2\rangle=-e_2^2/r\). Each projected energy now depends on the other site's coordinate, so its commutator with the other kinetic term differentiates that dependence. In a nondegenerate gapped vacuum the relevant off-site derivative generally is
\[
 \partial_{e_z}\langle H_y\rangle
 =-2\operatorname{Re}\langle\Omega|(\partial_{e_z}H_z)
 (H_{\rm fast}-E_0)_{\perp}^{-1}
 (H_y-\langle H_y\rangle)|\Omega\rangle,\qquad z\ne y .
\]
This gives a microscopic observable for the missing response. Equality of the total vacuum energy with a curvature functional fixes its sum over \(y\). The lapse bracket depends on the full spatially resolved response.

There is a further sharp sign test if such a projection gives a two-derivative Hamiltonian consisting of an ultralocal kinetic matrix and the usual smeared scalar curvature. At constant flat three-metric choose one lapse locally constant and the other's gradient zero with arbitrary symmetric Hessian \(S\). Varying \(\int g\sqrt q\,R\) with respect to \(q_{ij}\) at that point gives \(F(S)=S-(\operatorname{tr}S)I\). A Lie displacement with \(v=\nabla g\) changes \(q_{ij}\) by \(2S_{ij}\). Hence the kinetic map \(K\) from symmetric momenta to metric velocities must satisfy \(K F(S)=c S\) for all \(S\), with one nonzero normalization \(c\). The map \(F\) has eigenvalue \(+1\) on the five traceless directions and \(-2\) on the trace. Consequently \(K\) has eigenvalues \(c\) and \(-c/2\). An ordinary positive kinetic matrix on all six metric coordinates cannot obey this bracket. In canonical GR the unreduced signed direction participates in the Hamiltonian constraint. A positive *physical* Hilbert space can accommodate such a constraint; its existence and its specific realization do not follow from a sum of independent passive metric kinetic energies.

## An exact ambiguity at fixed total microscopic dynamics

There is a finite test of how much local time coupling can be inferred from an unsmeared vacuum. On a periodic lattice let \(D_i^+\) be a forward difference and \(D_i^-\) a backward difference, so their adjoints are \(-D_i^\mp\). For any smooth local symmetric function \(S^{ij}(e_x)\), change the microscopic density by \(D_i^-D_j^-S^{ij}(e_x)\). The *entire* constant-lapse Hamiltonian is identical to the original operator at every cutoff, including all excited levels, time evolutions and vacuum responses to the coframes. Summing by parts twice yields the change in a nonconstant local advance,
\[
 \delta C_f=\sum_x (D_i^+D_j^+f)_x\, S^{ij}(e_x).
\]
This is a physically distinct prescription for a spatially varying external clock. If the slow coordinates at each site are the components \(e_x^\alpha\) with \(T_x=\pi_x^T K\pi_x/2\), choose \(S^{ij}=L^{ij}{}_\alpha e^\alpha\) and constant \(K\). For \(\hbar=1\) the difference of the double commutators, acting on a coordinate, is exactly
\[
 [[C'_f,C'_g]-[C_f,C_g],e_z^\alpha]
 =K^{\alpha\beta}L^{ij}{}_\beta
  \big(g_z D_i^+D_j^+ f_z-f_z D_i^+D_j^+ g_z\big).
\]
Here the fast potentials commute with \(S\), the two improvements commute with each other, and the canonical position–momentum identity supplies the sign. With invertible \(K\), the map \(L\) can produce any chosen linear response to a smearing Hessian on the right-hand side. Even imposing rotation covariance in the continuum leaves independent weights for its trace and traceless parts. The construction adds no term to the closed-system Hamiltonian and uses the same geometries and clocks at constant lapse. Thus those closed-system experiments alone leave the first flat geometric bracket undetermined. A derivation of GR from this family needs a microscopic operation identifying local lapse insertions and their action on the geometry. The sign test above applies once that operation has independently yielded the locally smeared Einstein curvature density.

The spatially resolved energy derivative can be computed in the original chiral lattice and in a full cochain vacuum. The latter supplies a nonlinear curvature measurement with an explicit local time operation. A different scalar–Proca construction gives the stationary Einstein functional with a fixed absolute normalization, but an exactly flat time-dependent coordinate pulse exposes a failure of its clock transport. [Chiral response](CHIRAL_PROJECTED_LAPSE_CURVATURE.md) · [Local curvature measurement](HODGE_LOCAL_CLOCK_CURVATURE.md) · [Stationary action](STATIONARY_FINITE_NEWTON_LIMIT.md) · [Dynamical test](STATIONARY_CLOCK_PULSE.md)
