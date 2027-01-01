# The finite-mass Hodge vacuum under a physical shear test

The local cochain vacuum has the correct Euclidean Einstein curvature in its long-wavelength limit. Its exact quadratic response on flat four-space also determines a sharper test. Suppose one uses the finite-mass curvature functional as a Gaussian action for the metric and reinterprets one of its four Euclidean coordinates as imaginary physical time. The linearized tidal-curvature two-point function then has negative spectral weight on an open interval. The same obstruction holds for every nonzero finite mass filter in this scalar and one-form family with three ultraviolet moment cancellations. The microscopic oscillators themselves still have positive norms in their original, external time. [Microscopic Hamiltonian](HODGE_VACUUM_CURVATURE.md)

## An exact shear Hessian

Use \(ds^2=dt^2+e^{2\phi(t)}dx^2+e^{-2\phi(t)}dy^2+dw^2\). Its linear perturbation is transverse and traceless at momentum \((q,0,0,0)\). Work per transverse volume in the flat-space limit, or use normalized periodic plane waves and grow the box. In the orthonormal coframe and spatial Fourier representation put
\[
 (\alpha_1,\alpha_2,\alpha_3)=(1,-1,0),\qquad
 p_i=e^{-\alpha_i\phi}k_i,\qquad
 L=-\partial_t^2+\sum_i p_i^2 .
\]
The scalar Laplacian is \(L\). For a one-form \(a=(a_0,a_1,a_2,a_3)\), \(da\) has components \((\partial_t+\alpha_i\phi')a_i-i p_i a_0\) and \(i(p_i a_j-p_j a_i)\), and \(d^\dagger a=-\partial_t a_0-i\sum_i p_i a_i\). Squaring gives \(\Delta_1=LI_4+V\), with
\[
 V_{ii}=(\alpha_i\phi')^2-\alpha_i\phi'',\qquad
 V_{0i}=2i\alpha_i p_i\phi',\qquad V_{i0}=\overline{V_{0i}},
\]
and all other entries zero. Terms from \(L\) alone cancel in the heat-trace difference. Mixed second-order terms involving one scalar variation of \(L\) and one linear \(V\) vanish since the latter has pointwise trace zero.

Let \(z=q^2\), \(u>0\) be heat time and \(x=uz\). In the Duhamel expansion, the single quadratic insertion contributes \(-2uz\) times the flat heat density times \(|\phi_q|^2\). The two linear insertions have matrix trace \(2q^4+8q^2(k_1^2+k_2^2)\) in those units before the proper-time prefactor \(u^2/2\). The transverse Gaussian mean of \(k_1^2+k_2^2\) is \(1/u\), and completing the time-momentum square gives \(F(x)=\int_0^1 e^{-xv(1-v)}\,dv\). The net quadratic heat coefficient is therefore
\[
 (4\pi u)^{-2}\,2uz\,b(uz)|\phi_q|^2,\qquad b(x)=(2+x/2)F(x)-1 .
\]
In particular \(b(0)=1\), as required by the Einstein limit. This calculation keeps all orders in momentum at quadratic order in amplitude. The result can also be obtained from the endomorphism and connection form factors of the covariant heat kernel. [Codello and Zanusso](https://arxiv.org/abs/1203.2034)

Write \(\mu_j=m_j^2>0\), and \(w_j\) for the weights in the **heat** integral, so the four-mass example has \(w=(1,-3,3,-1)\) at \(\mu_j=jM^2\). The quadratic inverse response in our convention, up to a positive common factor, is
\[
 H(z)= z\int_0^\infty u^{-5/2}\Big(\sum_j w_j e^{-u\mu_j}\Big)b(uz)\,du.
\]
For the specified four masses \(H(z)/z>0\) near zero. Its massless propagator pole thus has the Einstein sign.

## The timelike cut

Assume \(\sum_j w_j\mu_j^n=0\) for \(n=0,1,2\). For \(\Re z>0\), integrate in \(u\), first combining the weights. Equivalently use a Mellin regulator, integrate the individual terms in the convergent half-plane and continue their sum. With \(A_j(v)=\mu_j+zv(1-v)\) this gives
\[
 H(z)=z\sum_jw_j\left[
 \int_0^1\left(2\Gamma(-3/2) A_j^{3/2}
 +\tfrac z2\Gamma(-1/2) A_j^{1/2}\right)dv
 -\Gamma(-3/2)\mu_j^{3/2}\right].
\]
Take principal powers. At \(z=-s+i0\) a cut opens when \(s>4\mu_j\). Over the contributing interval put \(d=s/4-\mu_j>0\) and \(D=d-s(v-1/2)^2\). The elementary integrals of \(D^{1/2}\) and \(D^{3/2}\) are respectively \(\pi d/(2\sqrt{s})\) and \(3\pi d^2/(8\sqrt{s})\). It follows exactly that
\[
 \operatorname{Im}H(-s+i0)
 =-\pi^{3/2}\sqrt{s}\,P(s/4),\qquad
 P(x)=\sum_j w_j(x^2-\mu_j^2)_+ .
\]
For \(M=1\), \(P(5/4)=9/16\) and \(P(10/4)=-3/2\). For any real polynomial \(L(z)\) added to the inverse response, the Gaussian shear covariance \(1/(H+L)\) has spectral density \(\operatorname{Im}H/(\pi|H+L|^2)\) on an open cut. Thus its continuous spectral weight is negative throughout \(4M^2<s<8M^2\), and is positive around \(10M^2\). The curvature difference \(R^{(1)}_{0x0x}-R^{(1)}_{0y0y}\) is proportional to \(z\phi_q\). This component is gauge invariant around flat space and even under time reflection. Its two-point spectral density has the same sign, since it gains a positive factor proportional to \(s^2\). Polynomial contact terms added to the covariance have no discontinuity. For a Hermitian physical observable the spectral weight at positive invariant mass is a sum of squared transition amplitudes. The computed cut violates that necessary condition for reflection positivity. [Spectral-density inversion](https://arxiv.org/abs/1012.1440)

## A sum rule for all finite filters in this family

Combine repeated masses first. For \(R>\max_j\mu_j\),
\[
 \int_0^R {P(x)\over x^2}\,dx
 =\sum_jw_j\big(R+\mu_j^2/R-2\mu_j\big)=0 .
\]
The first and third moment conditions (orders zero and two) make \(P\) vanish beyond the last threshold. The middle moment condition makes the displayed integral zero. Any nontrivial discrete filter has \(P\ne0\) on the first interval following its lightest mass. By continuity it takes both signs on open sets. Altering the finite masses, their signed multiplicities, the overall orientation or real local quadratic metric terms cannot restore positive spectral weight everywhere within this construction. Sending all masses to infinity first pushes the negative threshold to infinity and leaves a classical low-energy result. It does not provide a physical metric theory at any of the finite thresholds.

The statement concerns a Gaussian metric covariance, or the leading physical exchange when that inverse response controls a justified perturbation expansion. Fully interacting metric correlators, added propagating degrees of freedom and independent microscopic clocks require their own dynamical calculation. The result does not use a finite truncation of a higher-derivative series.

The executable diagonalizes the warped heat operators, compares the Euclidean integral with the complex continuation, and checks the two sides of the cut as well as the moment identity for a second uneven spectrum. Three heat responses at different momenta agreed within \(1.1\times 10^{-8}\). [Executable shear and spectral checks](scripts/tensor_hodge_shear_cut.py)
