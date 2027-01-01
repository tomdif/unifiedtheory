# One gravitational-wave polarization from a microscopic translation symmetry

A real Gaussian field with a distinguished spatial direction gives a positive microscopic realization of one metric shear. Translating this coordinate by a function of the other spacetime coordinates is an exact redundancy. The physical vacuum induces a finite response to curvature in that shear. Its time and space coefficients agree without a geometric kinetic term or a subtraction in the inertia. A higher spatial derivative in the distinguished direction allows an entire tower of translation charges. The second tensor polarization supplies an independent test which this model fails.

## A local clock operation

Let \(a\) range over \(t,x,z\) and let \(y\) have coordinate period \(L\). Work in natural units and take \(m,\Lambda>0\). Write \(r=e^s>0\) for a constant stretch of the \(y\) direction. In flat Euclidean base coordinates take the local quadratic form of one real field to be
\[
 S_E={1\over2}\int d^3x\,dy\,r
 \left[\sum_a|(\partial_a-B_a\partial_y)\phi|^2
 +m^2\phi^2+r^{-2}|\partial_y\phi|^2+
 {r^{-8}\over\Lambda^6}|\partial_y^4\phi|^2\right].
\]
The base derivatives have a common normalization as microscopic input. There is a preferred spatial direction in the ultraviolet. Time enters to second order. At \(B=0\), canonical quantization gives positive ordinary oscillators. The last term is a square of a local spatial derivative and introduces no additional time modes. No term involving only \(B\) has been added.

Relabeling \(\phi(x,y)\mapsto\phi(x,y+\lambda(x))\) with \(B_a\mapsto B_a+\partial_a\lambda\) preserves the form exactly. On a spatial regulator with circle momentum \(q\), one can implement this by site rotations \(e^{iq\lambda}\), link translations \(e^{-iq\int B}\), and the temporal generator \(i q\dot\lambda\) on the field and its covariant time derivative. The time evolution for a pure relabeling is the conjugated unperturbed evolution, including the endpoint unitaries. A smooth pulse returning to the identity at both ends produces exactly zero excitations at any frequency. The finite test uses a spatially nonuniform pulse generator. [Operator check](scripts/tensor_fiber_translation_vacuum.py)

At small momenta in the \(y\) direction the principal two-derivative part measures the line element
\[
 ds^2=g_{ab}dx^a dx^b+r^2(dy+B_a dx^a)^2 .
\]
For example the material dispersion in a constant \(B_x\) at \(r=1\) involves \((p_x-q B_x)^2+p_z^2+m^2+q^2+q^8/\Lambda^6\). Thus a weak \(B_x(t,z)\) actually changes the off-diagonal spatial metric seen by low-energy matter. At linear order on a flat background it is a cross-polarized wave for propagation along \(z\). This interpretation uses the spatial translation charge \(q\) itself in the material dispersion.

## The finite retarded response

A positive circle momentum \(q=2\pi n/L\), \(n>0\), and its negative in the real field give one complex oscillator field on the base. Its mass is
\[
 M(q/r)=\sqrt{m^2+(q/r)^2+(q/r)^8/\Lambda^6}.
\]
At constant \(r\), normalize the base field by a constant and take \(B\) on infinite flat base space. A single charged field gives the transverse inverse response at momentum \(k\hat z\),
\[
 {\cal K}_q(k,\omega)=s_P\,{q^2\over8\pi}
 \int_0^1{(1-2u)^2\,du\over\sqrt{M^2+u(1-u)s_P}},
 \qquad s_P=k^2-(\omega+i0)^2 .
\]
Indeed, expanding the complex Gaussian log determinant gives a bubble and the quadratic link contact. Gauge invariance cancels the zero-momentum constant. Combining the two denominators with \(u\), shifting the integration variable and using \(\int d^3l\,[(2\pi)^3(l^2+D)^2]^{-1}=1/(8\pi\sqrt D)\) gives the formula. A gauge-invariant spatial lattice, or the explicitly subtracted canonical expression below in infinite volume, fixes the constant. The square root is positive on the Euclidean axis and continued from there. The response is real below pair production. At small \(s_P\), its coefficient is \(q^2/(24\pi M)>0\). At *every* \(k\) its subthreshold zero lies exactly on \(\omega^2=k^2\).

The same prediction follows in physical time. In the following integral \(E_\pm=\sqrt{M^2+p_x^2+(p_z\pm k/2)^2}\), \(S=E_++E_-\). Below threshold,
\[
 {\cal K}_q=q^2\int {d^2p\over(2\pi)^2}\,p_x^2
 \left[{1\over2E_+^3}+{1\over2E_-^3}
       -{2S\over E_+E_-[S^2-(\omega+i0)^2]}\right].
\]
The last term comes from transitions from the vacuum to a particle and an antiparticle. The first two terms implement the uniform static gauge identity using a symmetric shift of the two integration variables. Their combination is integrable. In particular at \(k=0\) the inertia density is \((q^2/4)\int p_x^2(p^2+M^2)^{-5/2}d^2p/(2\pi)^2=q^2/(24\pi M)\). At \(k=\omega=0.8,\ q=0.83,\ M=1.35\) a separate integration over canonical momenta gives \(2.3\times10^{-17}\) in the test units. At \(k=0.8,\ \omega=0\) both formulas give \(0.004258204526\). These checks use distinct integral representations.

## Absolute coefficient and a cubic test

Writing \(F_{ab}=\partial_aB_b-\partial_bB_a\), the coefficient of \(\int d^3x\,F_{ab}F^{ab}\) in Euclidean signature is \(\sum_{n>0} q_n^2/[96\pi M(q_n/r)]\). The neutral field drops out. The same normalization follows from the curvature of the charged derivative in the heat coefficient. [Heat kernel coefficients](https://arxiv.org/abs/hep-th/0306138)

For \(L\to\infty\), the coefficient **per coordinate fiber length** becomes
\[
 C_F(r)={r^3\over192\pi^2}
 \int_0^\infty {v^2\,dv\over\sqrt{m^2+v^2+v^8/\Lambda^6}}.
\]
The integrand decays as \(\Lambda^3/v^2\), ensuring convergence of the absolute shear coefficient. At fixed constant stretch the result follows from the momentum Riemann sum and a summable tail. The same bounds hold for derivatives with respect to \(s\) on compact intervals. The small-external-momentum expansion can be taken inside this sum because \(M\ge m\). The base continuum and the full fiber tower thus coexist without a negative spectral weight. This construction concerns the vacuum response to \(B\); the background-independent absolute vacuum energy is UV divergent.

As a geometric comparison, a direct curvature reduction of the metric above at constant \(r\) gives \(R_4=R_3-r^2 F_{ab}F^{ab}/4\), \(\sqrt{g_4}=r\sqrt{g_3}\). Thus the entire constant-stretch dependence of the induced two-derivative shear term agrees with the Einstein expression in this sector, with
\[
 {1\over G_\times}={1\over3\pi}
 \int_0^\infty {v^2\,dv\over\sqrt{m^2+v^2+v^8/\Lambda^6}}.
\]
For \(m=0.8,\Lambda=1.2\) this is \(0.19038364\) in the indicated mass units. In particular \(dC_F/ds=3 C_F\), testing an insertion with zero base momentum of the fiber radius into two shear fields. This equality comes from the physical translation charges and the change of variables in their vacuum integral. A fixed finite set of charges with ordinary masses \(\sqrt{m^2+q^2/r^2}\) would instead give \(d\ln C_F/ds\le1\). At finite \(L\), the tower is discrete and \(C_F\) generally has finite-size corrections to the cubic test. The comparison uses the conventional circle reduction of gravity. [Tong, section 8.1](https://www.damtp.cam.ac.uk/user/dt281/string/string8.pdf)

This provides the complete linear inverse response of the vacuum to one prescribed metric polarization. If the only quadratic dynamics given to that polarization is stationarity of this induced action, it propagates on the base light cone with positive low-energy weight. Constructing a dynamical quantum measure for the metric, including possible nonperturbative effects of integrating a compact connection, would be an additional step.

## Testing the other polarization

Give the base a conventional spatial metric, and consider \(q_{xx}=e^{-2\sigma f(z)}, q_{yy}=e^{2\sigma f(z)}, q_{zz}=1,\ B=0\) at unit lapse. This tests the plus polarization with unit volume. The chosen completion uses the same covariant base gradient and the same proper fiber derivatives as above. At \(k=0\) a real mode contributes to the inertia density a momentum integrand
\[
 { (p_x^2-q^2-4q^8/\Lambda^6)^2
 \over 8(p_x^2+p_z^2+M(q)^2)^{5/2}} .
\]
The numerator comes from half the strain derivative of the squared frequency, and the scalar canonical mass is fixed by unit volume. For \(q\) in any fixed bounded interval and base momenta much larger than \(M(q)\), the angular integral is controlled by \(p_x^4\). A base cutoff \(P\) therefore gives \(3P/(128\pi)+o(P)\) per real fiber mode per unit base area. The same leading coefficient holds at any fixed nonzero axial wave number for a ripple with unit mean square, since the two particle energies see only a fixed momentum shift. Integrating any finite-width fiber momentum interval retains the positive divergence per four-dimensional volume. This is a failure in the second physical polarization of the specified microscopic clock. Selecting a different direction of propagation or rotating the distinguished ultraviolet direction changes the experiment.

The model supplies one exact subgroup of coordinate changes, the real-time light-cone response, and a cubic coefficient from the same vacuum. It singles out the \(y\) direction and assumes the flat base clock. It leaves arbitrary changes of time slicing, equality of the two tensor polarizations, and an autonomous microscopic measure for four-dimensional gravity unresolved. A model with two translation symmetries and a positive transfer in discrete base time gives a separate two-polarization result. [Two-polarization construction](TWO_FIBER_VACUUM_SHEAR.md) · [Stationary vacuum's tensor response](STATIONARY_TT_WAVE_TEST.md) · [Finite-dimensional and continuum checks](scripts/tensor_fiber_translation_vacuum.py)
