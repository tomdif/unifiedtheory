# Stabilizing a density-driven shear with two incompatible singlet bonds

The finite-heavy-scale connected Dirac model measures the same shear on a light particle and hole, while its real density coupling gives negative spatial vacuum stiffness. A nearest-neighbor spin dimer can stabilize every static Fourier mode with exactly zero added homogeneous inertia. It preserves the measured light dispersion. With an ordinary dynamical strain kinetic energy of fixed density, the stabilizing choice also produces a high-frequency shear branch with unbounded speed on lattice refinement. [Connected matter model](ISOLATED_MATTER_SHEAR.md) · [Microscopic spin, matter and frequency tests](scripts/tensor_singlet_density_gradient.py)

## What changes the static energy

For each prescribed, possibly inhomogeneous \(h\), any unitary \(U[h]\) gives exactly the same filled energy for \(D[h]\) and \(U[h]D[h]U[h]^\dagger\) at finite volume. This includes locally induced links \(U_x D_{xy}U_y^\dagger\) when all onsite terms transform as well. Differentiating this identity includes the commutator terms in both the first and second variations. With time-dependent frames, the term \(i\dot U U^\dagger\) accompanies the transformed Schrödinger Hamiltonian. A genuine common change of basis preserves the static stiffness and the covariantly compared dynamics.

Place one spin half at each end of every undirected nearest-neighbor bond. Use distinct spins for distinct bonds. Let \(P=|S\rangle\langle S|\) be the singlet projector, \(U_x=\exp(-ib h_x\sigma_z/2)\), and put
\[
 H_b=J\big[(1-P)+(1-P_{xy})\big],
 \qquad P_{xy}=(U_x\otimes U_y)P(U_x\otimes U_y)^\dagger,\quad J>0.
\]
Changing only the orientation of a single singlet projector would leave its spectrum constant for every \(h\). The two projectors compare two physically distinct exchange terms. The squared norm of the two spins is positive and each term is positive semidefinite. Uniform \(h(t)\) leaves the actual Hamiltonian and its singlet fixed at every time by the singlet's common-rotation symmetry. No clock-velocity term is needed.

Write \(\delta=h_x-h_y\). The overlap of the two singlets is \(\cos(b\delta/2)\). The four energies are \(J(1-|\cos(b\delta/2)|), J(1+|\cos(b\delta/2)|),2J,2J\). Near \(\delta=0\), the ground state is the singlet rotated on its first spin by half the relative angle. Thus
\[
 E_b(\delta)=Jb^2\delta^2/8+O(Jb^4\delta^4),
 \qquad \|\partial_\delta\Omega\|^2=b^2/16,\qquad I_\delta=b^2/(16J).
\]
At zero strain the only excited transition has gap \(2J\) and squared vertex \(J^2b^2/4\). The direct second-order contact is \(Jb^2/2\). The full Euclidean Hessian per relative strain is
\[
 \Gamma_b(i\nu)=\frac{Jb^2}{4}\left(1+\frac{\nu^2}{4J^2+\nu^2}\right).
\]
There is one bond per positive lattice direction and site. Per physical coordinate volume its static energy coefficient is \(F_{b,j}=Jb_j^2/(8a)\) for \((\partial_j h)^2\). The low-frequency mixed coefficient for \((\partial_j\dot h)^2\) is \(F_{b,j}/(4J^2)\). Orthogonality of the independent bond sectors makes these eigenvalue and response sums exact. The added spectrum does not depend on the light matter excitation at fixed \(h\); it leaves its energy difference and measured shear unchanged.

## Static stability over the full zone

Consider the connected four-flavor model with \(m=1,M=3,y=.9,c=.8,d=.3,t=1\) and \(c_z\) chosen as in the light-metric calculation. The density tangent is \(T=tX_2\). Use a central sine regulator, thermodynamic limit, and denote by \(H_a(q)\) the static matter-energy Hessian per mean-square Fourier source. The zero-transfer subtraction presumes the homogeneous strain is held fixed or its mass is separately tuned. The unsubtracted homogeneous Hessian is itself an independent stability condition.

The ultraviolet principal matrices can be diagonalized in the simultaneous eigenbasis of the two bit flips. Each branch has a four-component Dirac symbol with principal speeds \(c\pm d,c\mp d,c_z\), and \(T\) has eigenvalues \(\pm t\). For one branch with diagonal velocity matrix \(V\) and density charge \(t\), the transformation \(p'=Vp\) in the static density bubble gives energy coefficient \(-t^2(Vq)^2\log\Lambda/(12\pi^2\det V)\). Summing four flavors and eight sine nodes gives positive constants
\[
 C_x=C_y=\frac{8\cdot4t^2(c^2+d^2)}{12\pi^2(c^2-d^2)c_z},
 \qquad C_z=\frac{8\cdot4t^2c_z^2}{12\pi^2(c^2-d^2)c_z}.
\]
The Hessian coefficient is twice the energy coefficient. [Density bubble normalization](DIRAC_DENSITY_GRADIENT.md) · [Continuum Dirac polarization](https://arxiv.org/abs/1410.1547)

More precisely, fix a physical \(m_0\) exceeding the rest-matrix norm and a fixed low-momentum reference scale. For \(\widehat q_j=2\sin(aq_j/2)/a\), the static bound uniform over the centered zone is
\[
 H_a(q)-H_a(0)=
 -2\sum_j C_j\widehat q_j^2
 \log_+\!\frac1{a\max(|q|,m_0)}
 +O\!\left(|\widehat q|^2\right),
\]
where the constant may depend on the fixed matter parameters. For these parameters the unperturbed positive mass and off-diagonal Dirac kinetic block have gap at least \(m\), by the Schur complement. The remaining bounded term \(yY\) reduces that lower bound by at most \(|y|<m\). At momenta far from a sine node in physical units the minimum absolute energy also grows at least proportionally to the distance to the nearest node, up to a fixed additive constant. This follows from ellipticity of the four principal branches and the bounded rest matrix.

For details of the uniform error, use the symmetrized static two-resolvent bubble at \(p\pm q/2\) with the same imaginary-energy integration variable. When \(a|q|<\epsilon\), split fixed angle balls about the nodes at inner physical radius \(R=K\max(|q|,m_0)\), for a fixed sufficiently large \(K\) and small enough \(\epsilon\). On the outer shell all shifted resolvents obey \(\|(i\eta-D)^{-1}\|\lesssim(\eta^2+|p|^2)^{-1/2}\), with \(p\) centered at that node. Transfer differentiation uses \(\partial R=R(\partial D)R\). For \(1\le s\le4\) a derivative of order \(s\) of the sine dispersion is bounded by \(C |p|^{1-s}\) there. After integrating in \(\eta\), the fourth transfer derivative is \(O(|p|^{-5})\); its radial Taylor remainder integrates to \(O(|q|^4/R^2)\). In the second-derivative term, one rest-matrix insertion costs a relative \(O(m_0/|p|)\). Replacing the sines and their derivatives by the nodal linear symbol changes this term by \(O((a|p|)^2 |p|^{-3})\), since the value and velocity errors are respectively \(O(a^2 |p|^3)\) and \(O(a^2 |p|^2)\), and the second derivative is \(O(a^2|p|)\). Integrating both errors gives \(O(|q|^2)\). The angular integral of the remaining homogeneous degree \(-3\) coefficient gives the displayed logarithm.

For \(|q|\ge m_0\) the inner core bubble is \(O(R^2)\) even after shifting a cone: sum the occupied-to-empty squared vertices and bound the inverse energy denominator by the inverse absolute energy at one endpoint. The integral of \(1/(1+|p|)\) over each shifted core is \(O(R^2)\). The \(q=0\) core obeys the same bound. When \(|q|\le m_0\) a second-order transfer expansion within the fixed core uses its uniform gap and even symmetrization in \(q\) to give \(O(|q|^2)\). The region outside the fixed nodal angle balls is smooth and adds \(O(|q|^2)\). For \(|q|\ge\epsilon/a\) the whole shifted bubble is bounded by \(O(a^{-2})\) by the same one-endpoint estimate; there \(|\widehat q|^2\gtrsim a^{-2}\) and the displayed logarithm is bounded. Finally, replacing \(q_j^2\) by \(\widehat q_j^2\) in the logarithm incurs \(O(|q|^2)\), by boundedness of \(x^2\log(1/x)\) near zero.

Choose \(J=j/a\) with fixed \(j>0\), and \(b_j^2=8a[C_j\log(1/(a m_0))+F_{R,j}]/J\) for each bond orientation at sufficiently small \(a\). The logarithmic gradients cancel at low physical momentum. Sufficiently large finite \(F_{R,j}\) make the *total* subtracted static Hessian positive at every nonzero lattice wave vector: the uncancelled logarithm at larger \(q\) has the positive sign and the error is bounded by a fixed multiple of \(|\widehat q|^2\). The additional mixed temporal-gradient coefficient vanishes as \(a^2\log(1/a)\). The construction requires independently chosen static coefficients and does not derive their finite values or the homogeneous mass tuning from the connected matter.

## A fast strain branch in a canonical dynamical completion

Give \(h\) a local ordinary kinetic density \(I_0\dot h^2/2\), \(0<I_0<\infty\) fixed. The following statement is about the exact vacuum response at *quadratic order in \(h\)*. It keeps the retarded response of the matter and dimers. Allow a fixed additional bare spatial stiffness and a momentum-independent mass pin of size \(O(a^{-2})\), sufficient to tune the uniform connected-matter Hessian. At \(q=(\theta/a,0,0)\) with \(\theta\) in a fixed closed subinterval of \((0,\pi)\), all microscopic particle–hole transitions and the dimer transition lie below \(C/a\). The bounded onsite matter vertex has first spectral moment per volume at most \(C'/a^4\), since each cell has a fixed number of orbitals, the gaps are \(O(1/a)\), and the integrated transition strength is \(O(a^{-3})\).

Above all transitions the retarded static factor of the dimers is \(2+4J^2/(\omega^2-4J^2)\). The inverse propagator of \(h\) as a function of \(z=\omega^2\) there has form
\[
 -I_0 z+2F_{b,x}\widehat q_x^2
 \left(2+\frac{4J^2}{z-4J^2}\right)+B_a(q)
 +\int\frac{2\Delta\,d\mu_q(\Delta)}{z-\Delta^2},\qquad d\mu_q\ge0 ,
\]
with \(B_a(q)=O(a^{-2})\) for the stated mass and stiffness terms. This function decreases strictly. At \(z\asymp F_{b,x}/a^2\) the matter integral is \(O(1/(a^2 F_{b,x}))\) and the dimer correction is relatively \(O(1/F_{b,x})\). Bracketing about \(4F_{b,x}\widehat q_x^2/I_0\) gives a unique upper pole with
\[
 \omega(q)=\frac{2\sqrt{F_{b,x}/I_0}}{a}\,2\sin(\theta/2)
 [1+O(1/\log(1/a))].
\]
Its residue in the variable \(\omega^2\) has magnitude \(I_0^{-1}[1+O(1/\log(1/a))]\), as follows by differentiating the inverse propagator. Taking the secant slope at two angles gives a group velocity at least proportional to \(\sqrt{\log(1/a)}\) somewhere between them. Thus this specific dynamical completion has no regulator-independent maximum propagation speed, even though all added spin interactions are nearest-neighbor and the low-energy matter clock is unchanged. The result is a statement about a resolved high-frequency branch of the linearized problem; it does not establish the propagation of a fixed-bandwidth observable in a putative nonlinear continuum limit.

Direct diagonalization gives a dimer static Hessian \(0.306417500\), contact \(0.612835000\), and relative-coordinate inertia \(0.014480978\) for \(b=.73,J=2.3\). On a finite \(6^3\) momentum mesh, at \(a=.04\) and with a fixed finite spring added to the logarithmic part, the minimum subtracted Hessian per \(|\widehat q|^2\) over all 215 nonzero wave vectors changes from \(-0.924888\) to \(+2.341878\). In a separate high-frequency test, a fixed dimensionless momentum mesh resolves the pole using the exact transition spectrum on that mesh. At \(\log(1/a)=8,16,32,64\) the secant speeds were \(2.583,3.672,5.200,7.356\), with the last equal to \(0.99465\) of the predicted leading value. The finite mesh tests the high-pole estimate; the thermodynamic, uniform static result uses the integral bound above.
