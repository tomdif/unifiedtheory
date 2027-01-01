# What the Hodge vacuum measures beyond the metric

Consider the signed vacuum energy \(E_M=4\operatorname{Tr} f_M(\Delta_0)-\operatorname{Tr} f_M(\Delta_1)\), where \(f_M(\lambda)=\Delta_{M^2}^3\sqrt{\lambda+M^2}\) uses the forward difference. The masses are \(M,\sqrt2M,\sqrt3M,2M\). Assigning the positive spectral signs to boson pairs and the negative signs to filled fermion bands gives this energy convention. Reversing those physical assignments reverses every energy response below.

Use a smooth, oriented, closed Riemannian four-manifold. Weight the usual scalar and one-form inner products by \(e^{-2\Phi}\). For two-forms add \(\int\theta\,\alpha\wedge\beta\) to this weighted inner product. Positivity requires \(|\theta|<e^{-2\Phi}\). The operators \(\Delta_0=d^\dagger d\) and \(\Delta_1=dd^\dagger+d^\dagger d\) use these adjoints. The two spatial densities \(\Phi,\theta\) leave the metric principal symbols unchanged. The vacuum detects the gradients of \(\theta\) already at second order. An entire family of inhomogeneous \(\Phi\) profiles leaves the full spectra balanced.

## The local coefficient

Conjugate by \(e^{-\Phi}\) to use the ordinary Riemannian \(L^2\) measures. Write \(\nabla^2=\nabla_i\nabla^i\) and \(V=|d\Phi|^2-\nabla^2\Phi\). The scalar operator becomes \(-\nabla^2+V\). For constant \(\theta\) the one-form operator is
\[
 -\nabla^2+V\mathbf1+\operatorname{Ric}+2\operatorname{Hess}\Phi .
\]
For variable \(\theta\) the additional first-order term is \(C^i\nabla_i\alpha=-e^{2\Phi}*(d\theta\wedge d\alpha)\). The conjugation also generates a trace-free zero-order term. Completing the connection square in the one-form operator adds \(\tfrac14\sum_i\operatorname{tr} C_i^2\) to the traced potential. In a frame aligned with \(d\theta\) three \(C_i\)'s generate plane rotations, each with squared trace \(-2e^{4\Phi}|d\theta|^2\). The remaining \(C_i\) vanishes. Divergences of these skew matrices have zero trace. The local coefficient of \(t\) in \((4\pi t)^2(4K_0(t;x,x)-\operatorname{tr} K_1(t;x,x))\) is therefore
\[
 R+2\nabla^2\Phi-\tfrac32 e^{4\Phi}|d\theta|^2 .
\]
The ordinary scalar Laplacian term integrates to zero on the closed manifold. [Heat coefficients for operators of Laplace type, equations 2.1–2.4 and 4.27](https://arxiv.org/abs/hep-th/0306138)

## Response at every spatial wave number

On flat \(\mathbb R^4\) set \(\Phi\) constant and \(\theta(x)=\epsilon\cos(p\cdot x)\) with \(p\ne0\). Energy per volume is the periodic-background trace density, or equivalently the infinite-volume limit through compatible periodic boxes. The exact curvature at \(\epsilon=0\) is
\[
 \frac{E_M''(0)}{\operatorname{Vol}}
 =-\frac32 e^{4\Phi}|p|^2 M^3
     \int_0^1 C\!\left(x(1-x)|p|^2/M^2\right)\,dx ,
\qquad
 C(s)=\frac{1}{24\pi^2}\sum_{j=0}^{3}(-1)^j{3\choose j}(1+j+s)^{3/2}.
\]
The filter is strictly positive and decreasing. Three applications of the fundamental theorem of calculus give its positive representation
\[
 C(s)=\frac{1}{64\pi^2}\int_{[0,1]^3}
             (1+s+t_1+t_2+t_3)^{-3/2}\,d^3t .
\]
The long-wavelength coefficient is \(C(0)=(9\sqrt3-6\sqrt2-7)/(24\pi^2)\). For a real cosine, \(\langle|d\theta|^2\rangle=\epsilon^2|p|^2/2\), consistent with the second derivative of the integrated local heat term.

To obtain the finite-momentum result, the two Fourier components of the perturbation connect \(k\) to \(k+p\) and \(k-p\). For each connection the squared Frobenius norm of the one-form matrix is \(e^{4\Phi}|p\wedge k|^2/2\). The factor includes the squared amplitude \(1/4\) of one cosine component and the two nonzero singular values of the skew matrix. The second variation of the spectral trace consequently gives
\[
 -e^{4\Phi}\int_{\mathbb R^4}\frac{d^4k}{(2\pi)^4}
 |p\wedge k|^2\,
 \frac{f'_M(|k+p|^2)-f'_M(|k|^2)}{|k+p|^2-|k|^2}.
\]
At coincident arguments use \(f_M''\). The divided difference equals the average of \(f_M''\) over the segment between its arguments. The Laplace representation of \(f_M\) has density \(t^{-3/2} e^{-M^2t}(1-e^{-M^2t})^3/(2\sqrt\pi)\). Translating \(k\) by \(xp\) preserves \(p\wedge k\). The resulting Gaussian transverse second moment is \(3|p|^2/(2t)\), yielding the formula above.

At high wave number the second derivative per volume tends to the finite value
\[
 -e^{4\Phi} M^5\,\frac{31+12\sqrt2-27\sqrt3}{20\pi^2}.
\]
Indeed \(Q\int_0^1 C(Qx(1-x))\,dx\to2\int_0^\infty C(s)\,ds\). The change of variable \(s=Qx(1-x)\) on the two half-intervals proves this using \(C(s)=O((1+s)^{-3/2})\). Integrating the four-term expression for \(C\) then gives the stated constant.

The sign has a nonperturbative finite-volume check. On a flat torus at constant \(\Phi\), the diagonal matrix element of the perturbed \(\Delta_1\) on every free Fourier-polarization vector remains \(|k|^2\), since a periodic derivative \(d\theta\) has zero mean. The positive Laplace density makes \(f_M\) strictly convex. Scalar Jensen's inequality in each vector's spectral measure gives \(\operatorname{Tr} f_M(\Delta_1)\ge4\operatorname{Tr} f_M(\Delta_0)\); trace class justifies summation. A nonconstant smooth \(\theta\) couples at least one Fourier-polarization vector to a different momentum, making the inequality strict. Hence every such perturbation lowers the specified vacuum energy. This is a static susceptibility for a prescribed density.

## Volume weights invisible to all twists and all mass filters

On a rectangular flat four-torus let \(\theta\) be constant and \(\Phi(x)=\sum_{i=1}^4\phi_i(x_i)\), with each profile smooth and periodic. Insert arbitrary unitary boundary twists in the four directions. For each direction set \(A_i=\partial_i+\phi_i'\) on the corresponding twisted circle. The conjugated scalar operator is the sum of \(H_{i,-}=A_i^\dagger A_i\). On the \(j\)th one-form component it is the same sum with \(H_{j,-}\) replaced by \(H_{j,+}=A_jA_j^\dagger\).

The positive spectra of the one-dimensional partners agree by polar decomposition. For the trivial twist their kernels are spanned by \(e^{-\phi_j}\) and \(e^{\phi_j}\), respectively. For a nontrivial twist both kernels vanish. Separation of variables gives equality of the four entire one-form component spectra with the scalar spectrum. Thus \(E_M=0\) exactly at every mass and twist throughout this family, including nonconstant profiles with the same \(g\).

For general profiles the next heat coefficient detects an interaction. At flat \(g\) and constant \(\theta\), the integrated coefficient of \(t^2\) in the scalar-minus-one-form combination reduces to
\[
 \tfrac12\int\!\left[4V^2-\operatorname{tr}(V\mathbf1+2\operatorname{Hess}\Phi)^2\right]d^4x
 =-2\int |d\Phi|^2\nabla^2\Phi\,d^4x .
\]
Integration by parts on a flat torus gives \(\int(\nabla^2\Phi)^2=\int|\operatorname{Hess}\Phi|^2\). For the nonseparable unit-wave-number profile \(\Phi=\epsilon[\cos x+\cos y+\cos(x+y)]\), the last expression per volume is \(2\epsilon^3\). It contributes at order \(M\) to \(E_M\) and changes sign when the profile is reversed. The vanishing order-\(M^3\) dilaton term therefore has a different domain of validity from equality of full spectra.

The verifier integrates the original four-dimensional perturbation over unbounded momenta, independently evaluates the one-dimensional filter formula at \(|p|/M=0.4,1,3,8\), and diagonalizes finite torus Fourier matrices at nonzero cosine amplitudes. A separate twisted, weighted difference calculation compares all 840 scalar levels with every one-form component on the same four-dimensional regulator. [Executable spectral checks](scripts/tensor_hodge_extra_field_response.py)
