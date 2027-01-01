# A spatial shift from the five-bond clock

A curvature readout on the four-spin cell and its own five-bond exchange have a commutator that differentiates a longitudinal rod. Two nonuniform clock advances on neighboring cells give the shift of this rod and the actual matter energy current in a single operator identity. The real time advances obey this identity exactly on an axial lattice at finite spin capacity. The choice to use these terms together as a local clock is an input. The extension below distinguishes a closed axial deformation algebra from the choice of gravitational dynamics.

## An exact finite-spin clock bracket

Use the Frobenius inner product on symmetric spatial tensors. In each four-spin cell take the pair-singlet product \(\eta\) as phase reference. The other singlet is its unit-trace-direction excitation and the five spin-two states are its traceless excitations. Five equal Heisenberg bonds with the last within-pair bond omitted give excitation gaps \(-J,2J\), respectively, from \(\eta\). For \(R\) copies at a site let \(B(u)=R^{-1/2}\sum_r|\eta\rangle\langle u|_r\), and let \(U\) be their sum of the five-bond Hamiltonians relative to the reference, in units \(2J\). For real \(u\) define \(Q=(B+B^\dagger)/\sqrt2\), \(P=(B-B^\dagger)/(i\sqrt2)\). Throughout the entire cell Hilbert space,
\[
 [B(u),U]=B(Ku),\qquad [Q(u),U]=iP(Ku),\qquad
 Ku=u-\tfrac12\operatorname{tr}(u)I .
\]
Taking a difference of the two endpoint energies in each transition proves these identities, including on spectator levels. The phase reference is an excited singlet of this five-bond Hamiltonian. If its ground singlet is used instead, normalizing to its shear gap gives trace eigenvalue \(+1/3\). The operator on a Hessian then has an additional trace term of coefficient \(-5/9\). The alternate relational clock supplies an independently testable setting for the signed frequencies. [Cell and reference energies](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md) · [Conditional clock in a positive ground](FIVE_BOND_RELATIONAL_GROUND.md)

Take a periodic line in the \(z\) direction, spacing \(a\). Write \(\Delta_a N_x=(N_{x+1}-2N_x+N_{x-1})/a^2\), \(\ell=e_z e_z^t-I\), and \(b=K\ell=e_z e_z^t\). The axial curvature row of the spin model smeared with \(N\) reads \(C_Q[N]=\sum_x (\Delta_aN)_x Q_x(\ell)\). The matter energy densities \(h_x\) act in a separate register and commute at nonadjacent sites. Set
\[
 S[N]=C_Q[N]+g\sum_xN_x(U_x+h_x),\quad
 j_{x+1/2}=ia[h_x,h_{x+1}],\quad
 w_{x+1/2}=(N_x M_{x+1}-M_x N_{x+1})/a .
\]
The current orientation is fixed by the physical equation \(i[\sum h,h_x]=(j_{x-1/2}-j_{x+1/2})/a\). Directly at every \(R\),
\[
 \frac{[S[N],S[M]]}{ig}
   =\sum_x w_{x+1/2}
        \left(\frac{P_{x+1}(b)-P_x(b)}{a}-g j_{x+1/2}\right).             \tag{1}
\]
Indeed the two axial curvature readouts commute, the onsite exchanges commute, and the cross term is \(\sum_x(M\Delta_aN-N\Delta_aM)_xP_x(b)\). This coefficient is minus the backward divergence of \(w\). The adjacent matter commutators give the other term exactly. No stress tensor or desired continuum commutator was inserted for the matter current. The check uses all sixteen cell states and all 128 matter states of a seven-site spin ring. Since the spin residual is a sum of onsite identities, this also tests the tensor-product operator without forming the full product-space matrix. [Spin matrices, lattice identities and matter continuity check](scripts/tensor_exchange_lapse_rows.py)

The non-Hermitian row \(C_B+g(U+h)\) has the corresponding exact commutator \(g\sum w(\nabla^+ B(b)-igj)\), since the lowerings commute. It can enter a positive squared penalty. In three dimensions a cubic-symmetric Hessian uses the three axial second differences and the six face diagonals. In components take \(H_{ii}=\Delta_{e_i}N\), \(H_{ij}=(\Delta_{e_i+e_j}-\Delta_{e_i-e_j})N/4\) with denominator \(a^2\) in all differences. Then \(K(H-I\operatorname{tr}H)=H\). Write \(H=\sum_d F_d\Delta_d N\); the geometric term is exactly \(\sum_{x,d}w_{x,d}\nabla_d^+ B_x(F_d)\) in the lowering commutator. Each matter bond commutator has the same antisymmetrized pair of lapse samples for its displacement. At smooth wavelengths \(\sum F_d d_i d_j\) reconstructs a symmetric Hessian, and the geometric term tends to the tensor divergence tested by the vector \(N\nabla M-M\nabla N\). The multiple lattice edge weights coincide with samples of this vector only in that limit. This is a specified three-dimensional curvature stencil.

For **Hermitian** three-dimensional advances there is a further finite-capacity term. At one site,
\[
  [Q(u),Q(v)]=T(uv^t-vu^t)/(2R),\qquad
  T(A)=\sum_{r,ij} A_{ij}|i\rangle\langle j|_r .
\]
Here \(u,v\) are vectors in the six real tensor components. This term vanishes identically on an axial profile, where the local curvature coefficients are collinear. On a fixed occupation sector of at most \(n\) it is bounded by \(n\|uv^t-vu^t\|/(2R)\). It generally persists at finite capacity in three dimensions. Equation (1) alone has no generator of transverse-wave transport: if the matter is absent the spatially constant shift vanishes on a periodic line.

## Adding a wave that feels the shift

In the fixed-occupation canonical limit the local signed exchange is \((p^t Kp+q^t Kq-\operatorname{tr}K)/2\). Retain its momentum inertia. Remove the coordinate pin and choose a spatial spring \(q'^t Gq'/2\); prime denotes the longitudinal derivative. These changes to the clock density are additional dynamics. For a constant nonsingular symmetric \(G\), the term in the energy commutator quadratic in the waves is their current \(p^tKGq'\). If a constant shift is to transport **each** canonical coordinate at the same calibrated rate, \(KG=I\). Thus \(G=K^{-1}\), which acts as \(u\mapsto u-I\operatorname{tr}u\). This criterion includes the longitudinal channels. The physical tensor polarizations both have positive unit stiffness. The full signed expression is a candidate constraint generator; its conformal mode precludes an interpretation as an unrestricted stable oscillator energy. The fixed-occupation limit uses convergence of collective matrix elements. The bracket test in this section is classical or an adjoint-action test on linear fields. It does not construct a continuum quantum constraint operator.

On one ordinary transverse or matter channel the midpoint-bond harmonic density with mass \(m\) and speed \(c\) has exactly the quadratic lattice bracket
\[
 \{H[N],H[M]\}=c^2\sum_x w_{x+1/2}
        (p_x+p_{x+1})(q_{x+1}-q_x)/(2a).
\]
Choose cosine and sine lapses with the same wavevector. Then \(w\) is constant and the induced change of \(q\) and \(p\) is the same centered translation, multiplied by \(c^2 w\), independent of the mass. The checker verifies this on canonical phase space for general lapses as well. In the axial canonical model the linear curvature commutes with the added functions of coordinate and coordinate gradient. The geometric commutator therefore retains the linear longitudinal term of (1) while now transporting the spin waves themselves. A nongravitating scalar with normalized kinetic term must have \(c=1\) to share that shift.

## All three classical brackets on an axial metric

Normalize the generators in the continuum by dividing the preceding lapse by \(g\). Optionally add independent canonical scalars with unit blocks in \(K\), and extend \(\ell,b\) by zero on them. At zero potential define densities
\[
 h=\ell^t q''/g+\tfrac12(p^tKp+q'^tK^{-1}q'),\qquad
 d=b^tp'/g+p^tq'.
\]
Here \(\ell^t b=0\): a transverse-trace curvature covector is mapped to a longitudinal direction orthogonal to it. With \(D[v]=\int v d\), the actual action on the coordinates is \(\{q,D[v]\}=v q'-b v'/g\); on momenta it is \((vp)'\). Hence the positive length \(r=\exp(-g q_{zz})\) transforms by \(\{r,D[v]\}=(vr)'\). This takes the longitudinal spin logarithm as a length readout. Multiplication by a scalar function of the other shape coordinates would also transform as a length; identifying the physical rod requires a measurement.

Both \(h\) and \(d\) have spatial density weight two. In \(h\) the \(v''\ell^t q'/g\) variation cancels that of the spring because \(K^{-1}b=\ell\), and the candidate \(v'''\) term vanishes by \(\ell^tb=0\). In \(d\) the \(v'' b^tp/g\) terms cancel. The normal-normal bracket before the conversion of lapse is \(D[NM'-MN']\), by the calculation above. Convert physical proper time by \(H[N]=\int N h/r\). Bracketing \(1/r\) with \(h\) gives only an undifferentiated delta function, whose extra contributions cancel on antisymmetrization. The resulting identities hold off shell:
\[
 \{H[N],H[M]\}=D[(NM'-MN')/r^2],\quad
 \{D[v],H[N]\}=H[vN'],\quad
 \{D[v],D[w]\}=D[vw'-wv'] .
\]
Adding \(r^2V(\phi)\) for an ordinary scalar \(\phi\) to \(h\) preserves all three. At unit physical lapse a high-frequency matter wave measures coordinate speed \(1/r\) on a frozen background. Thus the same rod appears in the propagation test and the normal commutator. Numerically all three Poisson brackets were evaluated with derivatives of the *field-dependent* lapse on eight inhomogeneous off-shell field pairs. Treating the structure function as a constant changes the first example by 1.0468. [Axial Poisson brackets and optical checks](scripts/tensor_axial_exchange_deformations.py)

This algebra does not yet give Einstein plane-wave dynamics. For example, take physical diagonal logarithmic lengths \(L_i=-g q_{ii}\), \(L_z=0\), and let \(U=L_x+L_y\), \(s=(L_x-L_y)/2\). Along a null wave the constraints of the flat-target model give \(U''=U'^2/2-2s'^2\). Einstein's equation instead gives \(U''=-U'^2/2-2s'^2\). Both give the same leading shear focusing; the next order distinguishes them. For \(s=0.085\sin^4(\pi u)\) on a unit interval the exit log-area slopes are \(-0.087609117\) and \(-0.090718192\). [Unconstrained positive face model and focusing](COAREA_WAVE_OPTICAL_FOCUSING.md)

## Two flat coordinate systems determine the nonlinear vacuum sector with two symmetries

Consider a local two-derivative extension on a line. Let the physical transverse metric be \(A M\), where \(A>0\) is its area per coordinate cell, \(M\) is symmetric and positive with determinant one, and \(\rho=\log r\) is the longitudinal log length. Use \(y=(A,\rho,M)\). Assume an invertible sigma-model kinetic metric \(G\) independent of \(\rho\), inverse momentum and gradient metrics, and the improvement \(\partial_z^2 X(A)\), with \(G_{\rho I}=-\partial_I X\). Work in vacuum with zero cosmological constant, two commuting orthogonally transitive spacelike symmetries, and a parity-even action invariant under constant area-preserving changes of the transverse frame. We omit potentials, twists and higher derivatives. These hypotheses define the class for the following uniqueness result.

The prescribed improvement and the \(\rho\) column guarantee all three classical brackets for any such \(G\). The shift density is \(-p_\rho'+p_I y'^I\). In the lapse bracket the purely quadratic terms give \(p_Iy'^I\), and the mixed term uses \(\partial_I X\,G^{IJ}p_J=-p_\rho\). Integrating twice differentiations of a smearing by parts gives the derivative of this momentum. Under a spatial shift the affine variation of \(\rho\) is \(v'\), which cancels the \(v''\) term from the improvement in the transformation of the full energy. Conversion to proper lapse divides the energy density by \(e^\rho\) as above. Thus the bracket algebra allows arbitrary functions of area in the shape and area kinetic terms. The isotropy group \(SO(2)\) acts irreducibly on the two shape directions at \(M=I\). It allows only one invariant quadratic shape term and forbids a mixed area–shape term. Congruence transports this statement to every positive \(M\).

1. Choose flat null coordinates with longitudinal rod one and transverse lengths \(a(u)=a_0+a_1u\), \(b(u)=b_0+b_1u\), where \(u=t-z\) and both lengths stay positive. These metrics are flat because the only possible tidal components are proportional to \(aa''\) and \(bb''\). Set \(A=ab\), \(s=\tfrac12\log(a/b)\). At any prescribed \(A\), the two slopes can independently set \(A_u\) and \(s_u\). They satisfy \(A_{uu}=A_u^2/(2A)-2A s_u^2\). The candidate null constraint on this chart is
   \[
     X_A A_{uu}+(X_{AA}+G_{AA})A_u^2+G_{ss}s_u^2=0 .
   \]
   Comparing the independent coefficients gives \(G_{AA}=-X_{AA}-X_A/(2A)\) and \(G_{ss}=2A X_A\).
2. Use the flat Milne metric \(-dt^2+dz^2+t^2 dx^2+dy^2\), \(t>0\), for which \(A=t\) and \(\rho=0\). Variation of \(\rho\) in conformal base coordinates gives \(\Box_{\rm flat}X(A)=0\) solely from the \(G_{\rho I}\) term. In the Milne chart this forces \(X_{AA}(t)=0\) for every \(t>0\). Consequently \(X=\alpha A+\text{constant}\), with positive \(\alpha\) set by the shear normalization.

The resulting metric on the four field coordinates is
\[
 G_{IJ}dy^I dy^J
 =\alpha\left[-2dA\,d\rho-\frac{dA^2}{2A}
        +\frac A4\operatorname{tr}\big((M^{-1}dM)^2\big)\right].
\]
In conformal coordinates its quadratic action is the gauge-fixed kinetic part of
\[
 \frac{\alpha}{2}\int d^2x\,\sqrt{-\gamma}\,A
 \left[R[\gamma]+\frac{(\nabla A)^2}{2A^2}
 -\frac14\operatorname{tr}(M^{-1}\partial_\mu M\,M^{-1}\partial^\mu M)\right].
\]
This follows by integrating the first term by parts in \(\gamma=e^{2\rho}\operatorname{diag}(-1,1)\). The undetermined components of the base metric give the two null constraints
\[
 A_{\pm\pm}-2\rho_\pm A_\pm-\frac{A_\pm^2}{2A}
   +\frac{A}{4}\operatorname{tr}\big((M^{-1}M_\pm)^2\big)=0 .
\]
Direct reduction of the four-dimensional Ricci scalar on the block metric gives the same covariant action up to a boundary term. This identifies the whole vacuum Einstein system in this sector, including crossing waves with both polarizations. On seven inhomogeneous configurations the maximum discrepancy in the three brackets was below \(10^{-15}\). Already in the single-polarization model the selected field metric has \(R_{AsAs}=\alpha/(2A)\) in the curvature convention used by the checker. Hence an invertible local change of the field coordinates of the original flat kinetic model cannot supply the required interaction. Realizing the flat-coordinate tests as two measurements of a *single microscopic vacuum* is an outstanding physical requirement. [Symbolic selection and bracket checks](scripts/tensor_axial_exchange_deformations.py) · [Block-metric Ricci computation](COAREA_WAVE_OPTICAL_FOCUSING.md) · [Berger and Moncrief on the unpolarized Gowdy system](https://arxiv.org/abs/gr-qc/9307032)

## Quantum algebra of the free axial clock

There is a second test before the curved kinetic model is quantized. Take the flat free-field limit on a circle of length \(2\pi\), with integrations normalized by \(2\pi\), \(\hbar=1\), and the positive-norm oscillator representation for the absolute value of each kinetic eigenvalue. Normal order the massless nonzero modes with respect to this vacuum. Keep the actual sign \(\sigma_i\) of the exchange energy in the densitized normal generator. If \(L,\bar L\) are the two oscillator stress tensors for a channel, its quadratic contributions to \(H_n,D_n\) are respectively \(\sigma_i(L_n+\bar L_{-n})\) and \(L_n-\bar L_{-n}\). On the algebraic oscillator domain the chiral central term comes from \(\|L_{-n}|0\rangle\|^2=\tfrac12\sum_{k=1}^{n-1}k(n-k)=(n^3-n)/12\), for \(n>0\). The linear improvements in the two densities also commute to a scalar. Writing \(\nu=\sum_i\sigma_i\), the result in the given Fourier convention is
\[
 [D_n,H_m]=(n-m)H_{n+m}
 +\delta_{n+m,0}\left[\frac{\nu}{6}(n^3-n)+\frac{\ell^t b}{g^2}n^3\right]I .
\]
The opposite chiralities cancel the central terms in the other two commutators. The noncentral cross terms have the required coefficient by \(K\ell=b\). For five equal bonds, \(\ell^t b=0\) and \(\nu=4\) for all six axial components (\(\nu=2\) keeping only the four orthogonally transitive components). At \(n=3\) the six-field vacuum residual is exactly 16. A shift of the vacuum energy affects only the term linear in \(n\). Thus these generators cannot all annihilate a nonzero vector on a common invariant domain where the unmodified commutators hold. This test is for the free densitized normal generator in the stated representation. Quantizing division by the rod, quantizing the curved kinetic term, and building the physical space require separate arguments. [Fock matrix-element checks](scripts/tensor_axial_clock_schwinger.py) · [Related opposite-sign oscillator quantizations in dilaton gravity](https://arxiv.org/abs/hep-th/9505161)

An explicit change of microscopic parameters realizes the algebraic cancellation in this flat test. Write \(b=e_ze_z^t\), replace \(\ell\) by \(b-dI\), and use \(Ku=u-[d/(3d-1)]\operatorname{tr}(u)I\). Then \(K\ell=b\) and \(\ell^t b=1-d\). Taking \(d=1+g^2\nu/6\) cancels the cubic central term; shifting \(H_0\) by \(-\nu/12\) cancels the remaining linear term. Use four crossed bonds of strength \(J_c\) and a fifth internal bond of strength \(J_a\). The singlet and shear energies relative to the same reference are \(J_a-2J_c\) and \(J_a+J_c\). Their ratio equals the required trace eigenvalue \(-1/(3d-1)\) when \(J_a/J_c=2-1/d\). Both the measured curvature combination and the fifth bond have to change. The calculation gives a counterterm for this representation, with a signed normal generator and positive oscillator norm. A physical ground selecting these parameters, or passing the quantum constraint tests for the curved sector above, remains to be exhibited.

Three independent microscopic comparisons accompany these axial tests. A positive three-lab ground makes the finite shift from reversing two local clock advances directly readable on a rod. An energy-current bracket in a spin–matter ground can stay fixed as the measured vacuum spectrum changes. A three-dimensional face model gives a separate test of the lapse-gradient term needed on neighboring clocks. [Relational rod readout](RELATIONAL_CLOCK_SPATIAL_SHIFT.md) · [Vacuum spectral comparison](LAPSE_BRACKET_AND_VACUUM_PROPAGATION.md) · [Three-dimensional face bracket](FACE_LAPSE_REGISTER_BRACKET.md)

## What a flat-vacuum measurement can exclude

The original model already fails on a shear-free chart of Minkowski spacetime. Set \(a=b=1+ku\) in the first test. The physical \(U=\ln(ab)\) then has \(U_{uu}=-2k^2/(1+ku)^2\). The five-bond kinetic clock with its log-rod readout predicts the positive of this magnitude. The discrepancy requires neither a collision nor a curved background.

Even changing the rod coordinates and calibrating the clock by a field-dependent scalar cannot fix the local kinetic form for both polarizations. To see this exactly at finite cell amplitude, choose the phase of the reference real and write \(|\psi\rangle=\sqrt{1-z^\dagger z}|\eta\rangle+\sum_I z_I|I\rangle\). The Berry one-form is \(i(z^\dagger dz-dz^\dagger z)/2\), and the relative exchange energy is exactly \(z^\dagger Kz\). Eliminating the imaginary coordinates from the velocity term gives flat signed inertia. A rotation by \(\pi\) about the longitudinal axis preserves the two-symmetry metric and reverses the two mixed longitudinal–transverse components. Thus an equivariant choice of the four independent rod coordinates in this single real tensor must lie in its four-dimensional even subspace. An invertible rod map and scalar recalibration on that space give a conformally flat kinetic metric. In the selected target put \(v=\rho+\tfrac14\ln A\). Dividing by \(\alpha A\) yields the direct product \(-2d(\ln A)\,dv+h\), with \(h\) the shape metric of curvature \(-2\). For a product of two surfaces of curvatures \(k_1,k_2\), the four-dimensional square of the Weyl tensor is \(4(k_1+k_2)^2/3\), by contraction of the product Riemann tensor. Rescaling back gives \(C_{IJKL} C^{IJKL}=16/(3\alpha^2 A^2)\) everywhere. This rules out that class of redefinitions. Additional internal variables can produce a curved kinetic metric upon reduction.

There is a distinct flat-background test in three spatial dimensions. For a spatially covariant two-derivative ADM ansatz with constant coefficients, use \(N\sqrt q[aK_{ij}K^{ij}+bK^2+cR^{(3)}]\), zero cosmological term and no lapse derivatives. At a point on a slice \(T=f(\boldsymbol{x})\) in Minkowski spacetime with \(\nabla f=0\), its Hessian can prescribe any symmetric \(K_{ij}\) up to orientation. Gauss gives \(R^{(3)}=K_{ij}K^{ij}-K^2\). The local physical-lapse variation at fixed spatial metric velocity and shift is \(\sqrt q[-aK_{ij}K^{ij}-bK^2+cR^{(3)}]\). The realizable Hessians \(\operatorname{diag}(k,0,0)\) and \(\operatorname{diag}(k,-k,0)\) thereby impose \(b=-a\) and \(c=a\), respectively. Measuring just the *total* action of compact coordinate changes is weaker. The ADM identity and Gauss make the compactly supported changes in the integrals of \(R^{(3)}\) and \(K_{ij}K^{ij}-K^2\) vanish separately with the flat spacetime boundary held fixed. A local measurement of how a clock couples to a lapse perturbation is needed to distinguish \(c/a\) in that experiment.

For the curved two-symmetry target there is also a comparison to the **ordinary** one-loop sigma-model metric equation. With the preceding \(v\) its metric is \(\alpha[-2dA\,dv+A h]\). The nonzero Ricci blocks are \(\mathrm{Ric}_{AA}=1/(2A^2)\) and \(\mathrm{Ric}_{ij}=-2h_{ij}\) on shape indices. Substitution gives all local solutions of \(\mathrm{Ric}+2\nabla\nabla\Phi=0\):
\[
 \Phi=-2\rho-\tfrac14\ln A+pA+b.
\]
Indeed in \((A,v)\) the shape Hessian of \(F(A)+cv\) is \(-c h/2\) and its \(AA\) Hessian is \(F''\). The difference between any solutions has parallel gradient, lying in the Ricci kernel spanned by the parallel vector \(\partial_v\). It follows that only \(p,b\) are free. The scalar combination \(4|\nabla\Phi|^2-4\Box\Phi-R\) equals \(16p/\alpha\). This calculation illustrates why an area-only improvement cannot cancel the shape curvature in conventional quantization. The microscopic signed-energy oscillator has a different frequency prescription. Applying the conventional loop equation to its vacuum would require deriving the regulator and measure. [Tseytlin on null sigma models](https://arxiv.org/abs/hep-th/9205058)

A positive occupied spin register does produce the required area dependence of the spatial shear stiffness. Its dynamical limitations can be tested directly by measuring the spectrum of vacuum fluctuations. [Microscopic shape stiffness, spectral bound and independent spin-chain current](VACUUM_SHAPE_STIFFNESS_AND_CURRENT.md)

The signed null pair has since been coupled to a propagating Gaussian screen. A polynomial area lock yields the curved axial target and passes a finite-strength nonlinear focusing test. A three-dimensional screen with a filled probe band also produces the classical spatial-curvature potential from its ground energy. [Coupled axial clock](NULL_AREA_SCREEN_CLOCK.md) · [Three-dimensional induced curvature](VOLUME_SCREEN_INDUCED_CURVATURE.md)
