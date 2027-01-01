# Which spatial transport closes on six tensor components?

Consider a symmetric three-dimensional field \(z\), an ordinary scalar matter field \(\phi\), and spatial vector fields \(f,h\). Suppose the proposed vector generator acts by
\[
 \delta_f z=A+A^T+g\left(f\cdot\partial z+\rho(A)z\right),\qquad
 \delta_f\phi=g f\cdot\partial\phi,\qquad A_{ij}=\partial_i f^j .
\]
The symmetric-gradient normalization here is twice the one with unit-weight parentheses. Assume translation invariance, isotropy under proper rotations, a constant real map \(\rho\) linear separately in the first jet \(A\) and in \(z\), and the displayed principal transport. This covers an exactly affine action. In three spatial dimensions its complete Lie algebra closure gives two signs and one continuous parameter.

## The classification

Write \(A=K+\alpha I+X\), with \(K^T=-K\) and \(X\) symmetric trace-free. Decompose \(z=tI+Y\) in the same trace convention, and write \(U_0=U-\mathrm{tr}(U)I/3\). With \([U,V]=UV-VU\) and \(\{U,V\}=UV+VU\), every solution has the form
\[
 \rho(A)z=[K,z]+\alpha c z+c tX+
      \frac{4}{3c}\,\mathrm{tr}(XY)I+s\{X,Y\}_0,
 \qquad c\in\mathbb R\setminus\{0\},\qquad s\in\{-1,1\}.
 \tag{1}
\]
The covariant metric coefficients are \((s,c)=(1,2)\). The inverse metric expanded with the same affine shift has \((s,c)=(-1,-2)\).

**Proof.** Configuration-space vector fields act on the argument of the next variation. Thus the requested sign \([\delta_f,\delta_h]=-g\delta_{[f,h]}\) reduces to the ordinary representation and cocycle identities
\[
 [\rho(A),\rho(B)]=\rho([A,B]),\qquad
 \rho(A)b(B)-\rho(B)b(A)=b([A,B]),\quad b(A)=A+A^T .
\]
Constant spatial jets are necessary tests. They suffice since \(\partial[f,h]=f\cdot\partial B-h\cdot\partial A+[A,B]\) in our row convention. The ordinary product rule cancels the terms with second spatial derivatives of smearing fields. The scalar matter part closes for every solution.

The cocycle with a rotation \(K\) fixes \(\rho(K)z=[K,z]\), since \(b(K)=0\) and the image of \(b\) is all six coordinates. For \(\rho(I)\), rotations allow a coefficient \(a\) on the trace and \(b\) on the trace-free part. For \(\rho(X)\), the general isotropic map is
\(c t X+d\,\mathrm{tr}(XY)I+s\{X,Y\}_0\).
Indeed, the trace-free symmetric tensors carry spin two. Their tensor square contains spins zero and two once each, alongside spins one, three and four which do not occur in the output. This also covers proper rotations without assuming reflection symmetry. The cocycle with \(I,X\) gives \(b=c\).

For two trace-free shears the commutator on a third trace-free tensor \(Z\), minus the required rotation, equals
\[
 (s^2-1)[[X,Y],Z]+(cd-4s^2/3)
       \big(\mathrm{tr}(YZ)X-\mathrm{tr}(XZ)Y\big).
\]
The two expressions are independent. Take \(X=\operatorname{diag}(1,-1,0)\) and \(Y=Z=\operatorname{diag}(1,1,-2)\) to isolate the second. Take the same \(X\), with \(Y=E_{12}+E_{21}\) and \(Z=E_{13}+E_{31}\), to isolate the first. Hence \(s^2=1\) and \(cd=4/3\). In particular \(c\ne0\). Centrality of \(\rho(I)\) applied to \(\rho(X)I=cX\) gives \(a=b=c\). Sufficiency also follows directly from the metric realization below.

## The nonlinear metric identification

Set \(w=(c-2s)/3\) and \(T(tI+Y)=sc\,tI/2+Y\). Define a positive metric \(q\) near the flat point by
\[
 sI+gTz=s(\det q)^{w/2}q^s ,
 \qquad q^{+1}=q,\quad q^{-1}=\text{matrix inverse of }q .
 \tag{2}
\]
The determinant of the unsigned right-hand side is \((\det q)^{c/2}\), so this is an invertible pointwise change of field coordinates. At first order \(q=I+gz+O(g^2)\) in every chart. The ordinary covariant transformation of \(q\) induces (1) exactly. This establishes uniqueness up to a smooth algebraic field redefinition near flat metrics under the stated affine hypotheses. Densitized metric and inverse-metric coordinates are standard choices in gravitational field theory. [Ohta, Percacci and Pereira](https://arxiv.org/abs/1605.00454)

If the microscopic readout has fixed \(z\) in advance, the branches give distinguishable predictions. An isotropic dilation \(A=I\) on constant strain gives \(\delta z=2I+g c z\). With \(A=\operatorname{diag}(1,-1,0)\), an off-diagonal \(13\) shear has coefficient \(+s\), and a \(23\) shear has coefficient \(-s\). The dilation and one shear therefore suffice to distinguish all these actions in a calibrated coordinate. A flat-space first-order scalar–strain coupling has the same linear metric in every chart.

## A local spatial metric follows even for nonlinear pointwise actions

Let \(y=gz\) and absorb the common generator scale. Allow a smooth arbitrary fiber action \(V_A(y)\) linear in the spatial jet \(A\) and possibly nonlinear in \(y\). Keep the fixed transport \(f\cdot\partial y\), impose exact closure in a neighborhood of \(0\), and require only \(V_A(0)=A+A^T\). There exists a unique local positive spatial metric coordinate \(q(y)\) with \(q(0)=I\) transforming by congruence. Moreover \(Dq(0)=I\) on symmetric matrices.

To see this, use spatial vector fields linear near one point and constant fiber data there. Closure gives \([V_A,V_B]=-V_{[A,B]}\) in the configuration-vector-field convention. On \(GL^+(3)\) the fields \(G\mapsto AG\) satisfy the same bracket, so the nine-dimensional distribution spanned by \((AG,V_A(y))\) on the product is involutive. It projects isomorphically onto the group tangent space. Its integral leaves through \((I,y)\) therefore give the local left action \(\Phi_G(y)\). Equivalently its transport along group paths is locally path independent; right invariance of \(AG\) gives the composition rule. At the flat point every infinitesimal rotation vanishes, so \(\Phi_R(0)=0\) for nearby \(R\in SO(3)\). The map from symmetric \(S\) to \(\Phi_{\exp S}(0)\) has derivative \(2I\) at the origin and is a local diffeomorphism.

For each nearby state define
\[
 q\big(\Phi_{\exp S}(0)\big)=\exp(2S).
\]
Polar decomposition \(G=\exp(S)R\) now gives \(q(\Phi_G(0))=GG^T\). Applying this identity to products verifies congruence for every nearby state and group element. Transitivity gives uniqueness and the two matching derivatives give \(Dq(0)=I\). This proof also applies to the logarithmic chart below. It uses the six-dimensional field count, full symmetric-gradient rank, and exact first-jet closure. Microscopic derivation of this symmetry, a Hamiltonian for the resulting metric, and identification with an independent rod measurement are separate questions.

A conditional consequence concerns the bracket of two lapse deformations. Take scalar lapse smearings and suppose the measured bracket is a faithful spatial generator with vector \(C^{ij}(y)(N\partial_j M-M\partial_jN)\), where \(C\) depends only on the local field. The mixed Jacobi identity with one spatial generator requires covariance of this vector. The displayed lapse combination is a covector; its value at a point is arbitrary. Therefore \(C\) must transform as a contravariant tensor. Its value at a rotationally invariant origin is \(C(0)=\lambda I\), and the orbit identity above then fixes
\[
 C(\Phi_G(0))=G^{-T}C(0)G^{-1},\qquad C(y)=\lambda q(y)^{-1}.
\]
This determines the field dependence from the flat normalization. The existence, derivative order, and possible additional terms of a microscopic lapse bracket still require proof; symmetry alone leaves \(\lambda\), including its sign, free.

## Two restrictions relevant to a microscopic construction

**Order in the nonlinear expansion.** Allowing a term of order \(g^2 z^2\) changes the order-\(g^2\) bracket because its derivative acts on the order-one affine shift. For example take a physical rod readout \(q=\exp(gz)\). At a homogeneous strain its exact induced law has expansion
\[
 \delta_f z=2S+g[K,z]+\frac{g^2}{6}[z,[z,S]]+O(g^4),
 \qquad S=(A+A^T)/2 .
\]
At an inhomogeneous strain add \(g f\cdot\partial z\). Differentiating the exponential gives the exact shear operator \((g\,\mathrm{ad}_z)\coth(g\,\mathrm{ad}_z/2)S\), with limit \(2S\) on commuting directions. A pure dilation translates the logarithmic trace by a constant at every strain. This law closes even though its part linear in \(z\) has zero dilation slope. Accordingly (1) classifies exactly affine generators; closure of a more general series allows corrections in the next field order to participate.

**A positive holomorphic oscillator implementation.** Suppose the microscopic six polarizations themselves are annihilation amplitudes with fixed positive canonical inner product, and a unitary symmetry acts on them by this same affine holomorphic map. Preservation of their commutators requires the infinitesimal linear action to be skew adjoint for uniform, volume-preserving shears. In a continuum local test choose a divergence-free vector field equal to such a shear on a patch. Its transport is skew under spatial integration, so the fiber requirement holds there. The shear in the preceding test has real nonzero eigenvalues on the \(13\) and \(23\) subspaces for every \((s,c)\), excluding any such positive inner product. The algebra can act on real displacement coordinates with the conjugate momentum following the cotangent lift. Then a shear squeezes oscillator quadratures and mixes their creation and annihilation operators. Closure of differential annihilation constraints by itself does not assert unitary implementability of the transformations or microscopic invariance of the Hamiltonian.

The executable checks the affine bracket and cocycle on all pairs of matrix units at four rational parameter choices, derives the two independent shear conditions symbolically, verifies the finite nonlinear metric transformation and its inverse, measures the fourth-order remainder of the logarithmic chart, and recovers the metric after three noncommuting shear flows. The demonstration is a continuum first-jet classification. A finite-difference derivation of the product rule, the lapse bracket, and dynamical selection of any of the physical readouts are further requirements. [Reproduce the checks](scripts/tensor_spatial_transport_bracket.py)
