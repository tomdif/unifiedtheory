# Recovering material motion and its gravitational backreaction from one size comparison

A test on an inhomogeneous scalar field answers two questions at once. Its energy moves the relaxed volume of the local clock, and the derivative of that volume drives the same field. The two responses are reciprocal if the force on the size register equals the energy measured with the geometry held fixed. This gives a conditional classical Einstein–matter system, including gravitational backreaction. The sign and form of the required feedback can be calibrated through ordinary material recoil.

## What fixes the matter response of the size register

Use the canonical variables and normalization \(16\pi G=1\) of the [vacuum volume construction](YORK_VACUUM_VOLUME_DYNAMICS.md). Write \(y(x)=\log\phi(x)\) and \(g=e^{4y}q\). Let \(W\) be the comparator potential and \(V=\sqrt{\det g}\). Each matter apparatus supplies a positive energy density \({\cal E}_m(x;g,\chi,\Pi)\) on clamped rods. Assume it is local in the metric without metric derivatives, so changing the size at one point only changes the local matter energy there. A finite comparator can sample the energy at intermediate size settings and accumulate it along the logarithmic size interval. Its smooth law, with zero set at a reference size, is
\[
 W_m=-\int d^3x\int_{y_{\rm ref}}^{y(x)}
               {\cal E}_m(x;e^{4s}q,\chi,\Pi)\,ds .
\]
The finite readout can be signed. The feedback uses positive comparison penalties on differences between registers. There is no assumption that the material energy itself has negative eigenvalues. The subsequent argument concerns the regular classical limits of those measurements.

There is a converse within this apparatus. Let \(J=W_{yy}\) be the invertible self-adjoint size Hessian at the relaxed profile and let \(J N_f=8 f V\). Changing a matter input \(m=(\chi,\Pi)\) at fixed \(q,p,T\) changes the Hamiltonian \(H_f=(4/3)\int fV\) by
\[
 \delta_m H_f=-\int N_f\,\delta_m W_y .
\]
This follows by differentiating \(W_y=0\) and using \(\delta V=6V\delta y\). A material apparatus evolving at its clamped proper-time rate in the independently calibrated lapse measures \(\int N_f\,\delta_m{\cal E}_m\), with metric and lapse held fixed in this partial derivative. Agreement for arbitrary clock profiles and canonical matter variations requires \(\delta_m(W_y+{\cal E}_m)=0\) in every tested setting. Conversely this identity gives the measured response. Terms independent of matter can be calibrated in the vacuum and terms independent of size do not enter the comparison. This necessity statement applies on the accessible regular profiles. Its physical input is agreement with the clamped apparatus over those profiles. It gives an experimentally distinct alternative to simply measuring material pressure through \(\partial_y{\cal E}_m\).

In the vacuum \(W_y\) is minus the gravitational scalar constraint density on the York chart. Adding the material comparison therefore gives the zero graph of the total scalar constraint. The canonical one-form also gains \(\int \Pi\,\delta\chi\), so evolution on the joint scalar and spatial constraint surface agrees with canonical Einstein–matter evolution for material Hamiltonians obeying the deformation algebra. Independent material spatial currents enter the spatial constraint. The vacuum filter alone does not enforce that condition. [Canonical formulation of GR](https://arxiv.org/abs/gr-qc/0405109)

## Scalar rods and a source with measurable recoil

For a scalar the clamped energy has three separately adjustable gains,
\[
 {\cal E}_m=A\phi^{-6}+B\phi^2+C\phi^6,\qquad
 A=\frac{a\Pi^2}{2v},\quad B=\frac{b v}{2}q^{ij}\partial_i\chi\partial_j\chi,\quad
 C=v U(\chi),\qquad v=\sqrt{\det q}.
\]
The proposed size pointer contributes \(A\phi^{-6}/6-B\phi^2/2-C\phi^6/6\) up to a size-independent term. For a massless scalar the same vacuum solver can be used with \(s\) increased by \(a\Pi^2/(2v^2)\) and \(R(q)\) decreased by \(b|d\chi|_q^2/2\). Canonical differentiation of the relaxed volume gives the equations for both the gravitational and the material variables.

A direct calibration uses a flat rolling-scalar universe with proper-time scale factor \(t^{2/3}\), \(\chi=2\sqrt{2/3}\log t\) and \(U=(4/3)\exp[-\chi/\sqrt{2/3}]\). Its kinetic and potential energies are equal. The proper material energy in unit coordinate volume is \(8/3\), while its fixed-data derivative under spatial dilation vanishes all along the solution. These two candidate size forces are distinguished even in homogeneous data. Correspondence with independent proper-time scalar dynamics fixes the kinetic and potential gains in the chosen units. A configuration of six standing waves, sine and cosine partners in each coordinate direction, makes the stress pointwise homogeneous and isotropic while retaining a finite gradient recoil. The independently evolved solution agrees with the volume evolution to within \(6.4\times10^{-9}\) in the three tested observables. A gradient gain set to \(0.71\) is recovered as \(0.7100000000\) in the direct recoil experiment. This is a calibration of the apparatus. The numerical inputs are model settings. [Homogeneous recoil and standing-wave checks](scripts/tensor_york_material_homogeneous.py)

The inhomogeneous experiment evolves \(q,p,\chi,\Pi\) on a periodic three-torus with local clock rates varying in all three coordinates. All four Hamiltonian derivatives come from the relaxed volume. For independent diagnostics the script constructs spacetime Ricci from the emitted metric and the scalar d'Alembertian from the measured field at successive times. For unit gains the covariant tests are \(R_{\mu\nu}=\partial_\mu\chi\,\partial_\nu\chi/2\) and \(\Box_g\chi=0\). The data contain gravitational waves and a material wave carrying a spatial momentum balanced by the initial gravity data.

| Grid | Maximum Einstein–scalar residual | Maximum scalar wave residual |
| --- | ---: | ---: |
| \(9^3\) | 0.0011422 | 0.0000735 |
| \(13^3\) | 0.0004943 | 0.0000330 |
| \(17^3\) | 0.0002049 | 0.0000136 |

The maximum physical Ricci source was \(0.25681\) on the finest grid. All maxima refer to the same elapsed clock time. The two diagnostics use independent field derivatives and the integrator advances the classical volume Hamiltonian. [Inhomogeneous backreaction and clock tests](scripts/tensor_york_material_flow.py)

## Which matter gains survive the local clocks

With quadratic scalar kinetic and gradient gains \(a,b>0\), the scalar contribution to the normal-deformation bracket is \(ab\int\zeta^i\Pi\partial_i\chi\), where \(\zeta=g^{-1}(N_f\,dN_h-N_h\,dN_f)\). The coefficient follows by differentiating the two quadratic terms in the canonical bracket. Terms local in both lapses cancel under antisymmetrization. Independent geometrical transport gives the coefficient one. For states carrying opposite gravity and matter momentum, their clock-order difference therefore measures \((ab-1)\int\zeta^i\Pi\partial_i\chi\). Using two actual volume derivatives on physical initial data gives zero to nine decimal places for \((a,b)=(1,1),(2,1/2)\). At \((1,1.25)\) it gives \(0.005686026\), as predicted by the independently measured material flux. This condition fixes the scalar wave speed and leaves a field normalization free. Constraint propagation has previously been used to select the material light cone in other restricted action families. [Barbour, Foster and Ó Murchadha](https://arxiv.org/abs/gr-qc/0012089)

For a gauge field with electric and magnetic densities \(E,B\), the local quadratic Maxwell energy scales as \(\phi^{-2}\) at fixed canonical fields. Its size potential is half its measured energy. In an orthonormal frame write the most general local positive reciprocal quadratic energy as
\[
 2{\cal E}=E^t C E+2 E^t K B+B^t D B .
\]
The normal bracket measures \({\cal E}_E\times{\cal E}_B\). The independent spatial current is \(E\times B\), up to the Gauss constraint in the Lie transport of the potential. Requiring equality for all \(E,B\) implies \(C=\alpha I,\ D=\delta I,\ K=\theta I,\ \alpha\delta-\theta^2=1\). To see this, set \(B=0\), then \(E=0\). A linear map taking each vector to a parallel vector is scalar, so \(K^t\) is proportional to \(C\) and \(K\) is proportional to \(D\). When \(K=0\), the additional test \(E=B\) gives \(D\) proportional to \(C\) as well. The cross product identity \((Cx)\times(Cy)=(\det C)C^{-t}(x\times y)\) then gives the stated isotropic form and normalization. Conversely the stated matrices satisfy the bracket identically. The quadratic electromagnetic cone agrees with gravity, with a free impedance and an isotropic electric–magnetic mixing. Maxwell gauge symmetry and the choice of two transverse polarizations are inputs here.

More general material laws pass the geometric bracket with different characteristic speeds. For example take the positive scalar Hamiltonian density in orthonormal units \(\sqrt{1+\Pi^2}\sqrt{1+|d\chi|^2}-1\). Its derivatives satisfy \({\cal E}_{\Pi}{\cal E}_{\partial_i\chi}=\Pi\partial_i\chi\) for all data. On a homogeneous background \(\Pi=\Pi_0\), its small-signal speed squared is \(1/(1+\Pi_0^2)\). The common-cone inference above applies to a quadratic constitutive law or its zero-field vacuum tangent. Universal microscopic matter dynamics and a common quantum spacetime limit remain open. [Scalar sound response](https://arxiv.org/abs/hep-th/9904176) · [Nonlinear electromagnetic propagation](https://doi.org/10.1007/JHEP02(2024)186)
